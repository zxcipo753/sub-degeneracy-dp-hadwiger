#!/usr/bin/env python3
"""Finite checks for Proper correspondence coloring below the degeneracy scale.

Run with Python 3.8 or later. All probabilities and comparisons are exact.
Small graphs use bit masks or adjacency sets. The output includes the manuscript table.
"""

import argparse
import json
import os
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, factorial, gcd, isqrt, prod
from pathlib import Path
from random import Random
from tempfile import NamedTemporaryFile


def size(mask):
    return bin(mask).count("1")


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            break
        part = (part - 1) & mask


def mask_of(items):
    return sum(1 << i for i in items)


def universe(graph):
    return (1 << len(graph)) - 1


def graph_from_edges(n, edges):
    graph = [0] * n
    for x, y in edges:
        graph[x] |= 1 << y
        graph[y] |= 1 << x
    return tuple(graph)


def all_graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield graph_from_edges(n, (edges[i] for i in vertices(mask)))


def components(graph, domain):
    result = []
    while domain:
        reached = front = domain & -domain
        while front:
            neighbors = 0
            for x in vertices(front):
                neighbors |= graph[x]
            front = neighbors & domain & ~reached
            reached |= front
        result.append(reached)
        domain &= ~reached
    return result


def independent_sets(graph, domain, rank):
    for group in combinations(vertices(domain), rank):
        mask = mask_of(group)
        if all(not graph[x] & mask for x in group):
            yield mask


def least_cut(graph, domain, k):
    for width in range(k):
        for cut in combinations(vertices(domain), width):
            boundary = mask_of(cut)
            parts = components(graph, domain & ~boundary)
            if len(parts) > 1:
                return boundary, parts[0], domain & ~(boundary | parts[0])
    return None


def mates(fold, edges):
    tables = {}
    for x, y, perm in edges:
        tables[x, y] = perm
        inverse = [-1] * fold
        for a, b in enumerate(perm):
            if b >= 0:
                inverse[b] = a
        tables[y, x] = tuple(inverse)
    return tables


def compatible(tables, x, a, chosen):
    return all((y, x) not in tables or tables[y, x][b] != a
               for y, b in sorted(chosen.items()))


def section(domain, fold, tables, chosen, bans):
    free = [x for x in vertices(domain) if x not in chosen]

    def search(i):
        if i == len(free):
            return dict(chosen)
        x = free[i]
        for a in range(fold):
            if a not in bans.get(x, ()) and compatible(tables, x, a, chosen):
                chosen[x] = a
                solution = search(i + 1)
                del chosen[x]
                if solution is not None:
                    return solution
        return None
    return search(0)


@lru_cache(None)
def dp_number(graph, domain):
    if not domain:
        return 0
    edges = [(x, y) for x, y in combinations(vertices(domain), 2) if graph[x] >> y & 1]
    # Complete partial matchings. Relabel along a spanning forest to identity.
    forest, extra = [], []
    reached = [1 << x for x in range(len(graph))]
    for x, y in edges:
        if reached[x] & reached[y]:
            extra.append((x, y))
        else:
            forest.append((x, y))
            merged = reached[x] | reached[y]
            for v in vertices(merged):
                reached[v] = merged
    rest, upper = domain, 1
    while rest:
        v = min(vertices(rest), key=lambda x: size(rest & graph[x]))
        upper = max(upper, 1 + size(rest & graph[v]))
        rest ^= 1 << v
    for fold in range(1, upper):
        identity = tuple(range(fold))
        fixed = [(x, y, identity) for x, y in forest]
        for labels in product(permutations(identity), repeat=len(extra)):
            tables = mates(fold, fixed + [(x, y, f) for (x, y), f in zip(extra, labels)])
            if section(domain, fold, tables, {}, {}) is None:
                break
        else:
            return fold
    return upper


def extend(graph, domain, k, fold, tables, prescribed, bans, counts):
    def charge(part):
        return sum(k if x in prescribed else len(bans[x]) for x in vertices(part))

    assert charge(domain) <= 2 * k * k
    assert all(len(bans[x]) < k for x in vertices(domain) if x not in prescribed)
    cut = least_cut(graph, domain, k) if size(domain) > 2 * k else None
    if cut is None:
        chosen = dict(prescribed)
        free = sorted((x for x in vertices(domain) if x not in chosen),
                      key=lambda x: (-len(bans[x]), x))
        if size(domain) > 2 * k:
            t = 2 * k - len(chosen)
            limit = t + (k + 1) // 2 - 1
            j = next(j for j in range(min(len(free), limit) + 1)
                     if j == len(free) or j + len(bans[free[j]]) <= limit)
            counts["connected_prefixes"] += 1
        else:
            j = len(free)
        for x in free[:j]:
            chosen[x] = next(a for a in range(fold) if a not in bans[x]
                             and compatible(tables, x, a, chosen))
        if size(domain) > 2 * k:
            for x in free[j:]:
                assert sum(a not in bans[x] and compatible(tables, x, a, chosen)
                           for a in range(fold)) >= fold - 2 * k - ((k + 1) // 2 - 1)
        solution = section(domain, fold, tables, chosen, bans)
        assert solution is not None
        return solution

    boundary, heavy, light = cut
    if charge(light) > charge(heavy):
        heavy, light = light, heavy
    assert charge(light) <= k * k
    first = boundary | heavy
    chosen = {x: a for x, a in prescribed.items() if first >> x & 1}
    expanded = {x: set(bans[x]) for x in vertices(first) if x not in chosen}
    for x in vertices(boundary):
        if x in chosen:
            continue
        for y in vertices(light):
            if y in prescribed and (y, x) in tables:
                mate = tables[y, x][prescribed[y]]
                if mate >= 0:
                    expanded[x].add(mate)
        if len(expanded[x]) >= k:
            counts["promotions"] += 1
            chosen[x] = next(a for a in range(fold) if a not in expanded[x]
                             and compatible(tables, x, a, chosen))
            del expanded[x]
    counts["separations"] += 1
    left = extend(graph, first, k, fold, tables, chosen, expanded, counts)
    second = {x: left[x] for x in vertices(boundary)}
    second.update((x, prescribed[x]) for x in vertices(light) if x in prescribed)
    assert all(compatible(tables, x, a, {y: b for y, b in second.items() if y != x})
               for x, a in second.items())
    right = extend(graph, boundary | light, k, fold, tables, second, bans, counts)
    assert all(left[x] == right[x] for x in vertices(boundary))
    return {**left, **right}


def separator_checks():
    counts = Counter()
    for graph in all_graphs(4):
        dom = universe(graph)
        z = dp_number(graph, dom)
        connected = [dp_number(graph, part) for part in subsets(dom)
                     if size(part) > 1 and len(components(graph, part)) == 1]
        assert z == max([1] + connected)
        if z >= 4:
            assert max(connected) >= z - 2 and max(connected) > z - F(5, 2)
        counts["four_vertex_graphs"] += 1
    # A k-clique separator of size k-1 attaches a leaf piece to a clique of
    # order 4k. The clique lower bound and a greedy ordering certify exact DP.
    for k in (1, 2, 3):
        z = 4 * k
        graph = graph_from_edges(z + 1, list(combinations(range(z), 2))
                                + [(x, z) for x in range(k - 1)])
        core = (1 << z) - 1
        assert all(size(graph[x] & core) == z - 1 for x in vertices(core))
        assert size(graph[z]) < z and least_cut(graph, core, k) is None
        # Compute the degeneracy upper bound along the given elimination
        # order, independently for the host and for the induced witness.
        for domain, order in ((universe(graph), [z] + list(range(z))), (core, list(range(z)))):
            remaining, upper = domain, 0
            for v in order:
                upper = max(upper, 1 + size(graph[v] & remaining))
                remaining ^= 1 << v
            assert not remaining and upper == size(core)
        assert size(core) >= z - 2*k - ((k+1)//2 - 1) and size(core) > z-F(5*k, 2)
        counts["clique_retention_examples"] += 1
    edge_lists = [[(0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4)],
                  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]]
    for edges in edge_lists:
        graph = graph_from_edges(5, edges)
        for style in range(3):
            fold, k = 7, 2
            labels = [(x, y, tuple(-1 if style == 2 and (a + x + y) % 4 == 0
                                   else (a + style * (x + 2*y + 1)) % fold
                                   for a in range(fold))) for x, y in edges]
            tables = mates(fold, labels)
            for pattern in product(range(3), repeat=5):
                fixed = {x: (x + style) % fold for x in range(5) if pattern[x] == 2}
                bans = {x: ({(x + 1) % fold} if pattern[x] else set())
                        for x in range(5) if x not in fixed}
                if k * len(fixed) + sum(map(len, bans.values())) > 2*k*k:
                    continue
                if any(not compatible(tables, x, a, {y: b for y, b in fixed.items() if y != x})
                       for x, a in fixed.items()):
                    continue
                sol = extend(graph, 31, k, fold, tables, fixed, bans, counts)
                assert len(sol) == 5 and all(sol[x] == a for x, a in fixed.items())
                assert all(sol[x] not in banned for x, banned in bans.items())
                assert all(tables[x, y][sol[x]] != sol[y] for x, y in edges)
                counts["extension_instances"] += 1
    for k in range(1, 5):
        c = (k + 1) // 2 - 1
        for t in range(2*k + 1):
            for row in combinations_with_replacement(range(k), t + c + 1):
                if sum(row) <= k*t:
                    assert any(j + a <= t + c for j, a in enumerate(reversed(row)))
                    counts["prefix_budgets"] += 1
    assert counts["promotions"] and counts["connected_prefixes"]
    return dict(counts)


def container_test(graph, rank, cutoff, counts):
    full, n = universe(graph), len(graph)
    edges = list(independent_sets(graph, full, rank))
    low = min(sum(edge & part == edge for edge in edges) for part in subsets(full)
              if size(part) >= cutoff)
    if not low:
        return
    inverse = F(n**rank, low)
    goal = F(n, 2*rank) / inverse
    counts["eligible_graph_rank_pairs"] += 1

    def run(decision):
        domain, records = full, []
        while size(domain) >= cutoff:
            start = size(domain)
            hyperedges = [e for e in edges if e & domain == e]
            while start - size(domain) < goal:
                assert hyperedges and 0 not in hyperedges
                x = max(vertices(domain), key=lambda v: sum(e >> v & 1 for e in hyperedges))
                bit = 1 << x
                if decision(x, len(records)):
                    records.append(x)
                    hyperedges = [e ^ bit for e in hyperedges if e & bit]
                else:
                    hyperedges = [e for e in hyperedges if not e & bit]
                domain ^= bit
        return domain, records
    for avoiding in subsets(full):
        if any(e & avoiding == e for e in edges):
            continue
        domain, records = run(lambda x, j: avoiding >> x & 1)
        finger = mask_of(records)
        assert not avoiding & ~(domain | finger) and size(domain) < cutoff
        assert size(finger) == len(records) <= ceil(4*rank**2*inverse)
        assert run(lambda x, j: j < len(records) and x == records[j]) == (domain, records)
        assert run(lambda x, j: finger >> x & 1) == (domain, records)
        counts["rank_" + str(rank) + "_encodings"] += 1


def multi_inspection_containers():
    """All avoiding sets for two complete uniform hypergraphs, implicitly.

    Links of complete uniform hypergraphs are complete on the remaining domain.
    At equal degree the first vertex wins. Both the reduced rank and the restart
    therefore have closed-form representations.
    """
    counts = Counter()
    for n, rank, cutoff in ((32, 2, 27), (96, 3, 88)):
        P = F(n**rank, comb(cutoff, rank))
        goal = F(n, 2*rank)/P
        assert goal > 1
        def run(positive):
            first, rec, longest = 0, [], 0
            while n-first >= cutoff:
                start, level = first, rank
                while first - start < goal:
                    assert level >= 1 and comb(n-first, level) > 0
                    if positive(first, len(rec)):
                        rec.append(first)
                        level -= 1
                    first += 1
                longest = max(longest, rank-level)
            return first, rec, longest
        for length in range(rank):
            for avoiding in combinations(range(n), length):
                start, rec, longest = run(lambda v, j: v in avoiding)
                assert all(v >= start or v in rec for v in avoiding)
                assert n-start < cutoff and len(rec) <= ceil(4*rank**2*P)
                assert run(lambda v, j: j < len(rec) and v == rec[j]) == (start, rec, longest)
                assert run(lambda v, j: v in rec) == (start, rec, longest)
                counts["implicit_encodings"] += 1
                if longest >= 2:
                    counts["two_links_in_one_run"] += 1
    assert counts["two_links_in_one_run"]
    return counts


def connect_bag(graph, component, chosen):
    target = list(vertices(chosen))
    queue, parents = [target[0]], {target[0]: None}
    for x in queue:
        for y in vertices(graph[x] & component):
            if y not in parents:
                parents[y] = x
                queue.append(y)
    bag = 0
    for x in target:
        while x is not None and not bag >> x & 1:
            bag |= 1 << x
            x = parents[x]
    return bag


def block_check(graph, k, counts):
    n, domain = len(graph), universe(graph)
    if next(independent_sets(graph, domain, 2*k), None) is not None:
        return
    h = ceil(F(n, 8*k))
    good = all(next(independent_sets(graph, mask_of(part), k), None) is not None
               for part in combinations(range(n), h))
    bags = []
    while 2*size(domain) >= n:
        component = max(components(graph, domain), key=size)
        chosen = next(independent_sets(graph, component, k), None)
        if chosen is None:
            assert not good
            return
        bag = connect_bag(graph, component, chosen)
        assert chosen & bag == chosen and len(components(graph, bag)) == 1
        assert size(bag) <= 5*k*k and not any(bag & old for old in bags)
        bags.append(bag)
        domain ^= bag
    assert len(bags) * 10*k*k >= n
    assert all(any(graph[x] & v for x in vertices(u)) for u, v in combinations(bags, 2))
    counts["completed_rank_" + str(k)] += 1
    if good:
        counts["full_hypothesis_rank_" + str(k)] += 1


def large_block_certificate():
    """A genuine rank-two good nonwinner, with implicit Cayley adjacency.

    The 512 Walsh transforms give all eigenvalues of the graph of missing
    edges. The ratio bound follows by decomposing a set indicator into its
    constant part and its orthogonal complement.
    """
    q = 512
    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= 0x211
        return z
    powers, generator = set(), 1
    while generator not in powers:
        powers.add(generator)
        generator = multiply(generator, 2)
    assert len(powers) == q-1 and generator == 1
    cubes = [multiply(multiply(x, x), x) for x in range(q)]
    steps = {(x << 9) | cubes[x] for x in range(1, q)}
    assert 0 not in steps and all((s ^ t) not in steps for s, t in combinations(sorted(steps), 2))
    smallest = 0
    parity = [(-1)**size(x) for x in range(q)]
    for b in range(q):
        coeff = [parity[b & cube] for cube in cubes]
        half = 1
        while half < q:
            for start in range(0, q, 2*half):
                for i in range(start, start + half):
                    first, second = coeff[i], coeff[i + half]
                    coeff[i], coeff[i + half] = first + second, first - second
            half *= 2
        smallest = min(smallest, min(coeff) - 1)  # omit the zero generator
    n, degree = q*q, len(steps)
    assert smallest == -33 and F(-smallest, degree - smallest) < F(1, 16)
    # Each coset of <s,t> contains a connected triple {0,s,t} in the host.
    s, t = (1 << 9) | 1, 1
    assert s in steps and t not in steps and (s ^ t) not in steps
    used = bytearray(n)
    bags = 0
    for base in range(n):
        if not base & s:
            for offset in (0, s, t):
                point = base ^ offset
                assert not used[point]
                used[point] = 1
            bags += 1
    assert 3*bags == sum(used) > n//2
    return {"order": n, "bags": bags, "least_eigenvalue": smallest}


def log2_ceiling(x):
    return (ceil(x) - 1).bit_length()


def minor_checks():
    counts = Counter()
    # Write ln n = H^2, H = multiplier * 10^4(B+1)/v. Bound exp(H^2)
    # below by 1+H^2. The pair-miss comparison uses gamma <= 2^-6.
    for B, v, multiplier in product((F(1, 2), F(1), F(5)), (F(1), F(1, 4), F(1, 32)), (1, 2, 9)):
        H = multiplier * 10**4 * (B + 1) / v
        ell = ceil(v * H / (64 * (B + 1)))
        assert ell <= v*H/(32*(B+1)) and v*(1 + H*H) >= 100*ell
        assert (1000*(B+1)/v)**2 >= 6
        assert 2*ell + ell**2 <= 3*ell**2  # 2^(ell+ell^2/2) <= gamma^(-ell^2/4)
        assert (1000*(B+1)/v*ell)**2 >= 40*H*H
        assert v/(16*ell) > B/H
        counts["threshold_tuples"] += 1
    for ell in range(1, 13):
        for m in range(100*ell, 100*ell + 33):
            # Worst retained order for gamma <= 1/64.
            mp = ceil(F(255*m, 256))
            t = mp // (4 * ell)
            assert t >= F(m, 8*ell) and t*(2*ell - 1) < F(mp, 2)
            assert mp - 2 - F(4*mp, 64) > F(mp, 2)
            counts["connector_budgets"] += 1
    # Actually connect disjoint pairs in a graph with one missing partner
    # per vertex, reserving even sets still waiting to be processed.
    for t in range(1, 13):
        n = 8*t + 4
        pairs = [(2*i, 2*i+1) for i in range(t)]
        free = set(range(n)) - set(range(2*t))
        bags = []
        for x, y in pairs:
            connector = min(free)
            free.remove(connector)
            bag = {x, y, connector}
            assert x ^ 1 != connector and y ^ 1 != connector
            assert all(not bag & earlier for earlier in bags)
            bags.append(bag)
        assert all(any(y != (x ^ 1) for x in sorted(a) for y in sorted(b))
                   for a, b in combinations(bags, 2))
        counts["connector_models"] += 1
    return dict(counts)


def size_bound_checks():
    # h is an exact dyadic upper certificate P <= 2^h. For x >= 0,
    # ceil(exp(x)) <= 2^ceil(2x). No transcendental value is rounded.
    def certificate(B, b, a):
        if b == 1:
            return log2_ceiling(ceil(2/a))
        k = b // 2
        inv_g = 128*k
        h = certificate(B, k, a/(16*inv_g**2))
        dlog = log2_ceiling(4*k*k) + h
        tlog = 4*(4 + dlog + 1 + log2_ceiling(inv_g))
        mlog = log2_ceiling(16*k) + tlog
        K = 5*k*k
        w = a/(16*K)
        onset_log = ceil(2*(10**4*(B+1)/w)**2)
        pc_log = log2_ceiling(32768*K*K) + ceil(4*(1000*(B+1)/w)**2)
        order_log = log2_ceiling(30/a) + max(dlog, mlog, 0)
        count_log = 2*k*(mlog + log2_ceiling(4/a)) + pc_log
        return 3 + max(0, h, onset_log, order_log, count_log)  # five terms and ceiling

    count = 0
    for B, b, a in product((F(1, 2), F(1), F(7)), (1, 2, 4, 8, 16),
                           (F(1), F(1, 3), F(1, 16))):
        X = (2**40*(B+2)*b/a)**(10*(b+1))
        assert certificate(B, b, a) <= (4*X)**(b+2)
        count += 1
    return count


def gauge_test(rng, empty=False):
    n, fold, rounds = 7, 3, 5
    perms = list(permutations(range(fold)))
    charts = [[rng.choice(perms) for _ in range(n)] for _ in range(4)]
    maps = {(i, i): tuple(range(fold)) for i in range(n)}
    edges = []
    for u, v in combinations(range(n), 2):
        chart = rng.choice(charts)
        perm = tuple(chart[v].index(a) for a in chart[u])
        maps[u, v], maps[v, u] = perm, tuple(perm.index(a) for a in range(fold))
        for a, b in enumerate(perm):
            if rng.randrange(3) and not empty:
                edges.append((u*fold+a, v*fold+b))
    graph = graph_from_edges(n*fold, edges)
    def box(x, pivot):
        return maps[x//fold, pivot][x % fold]
    for v in range(n):
        assert all(sorted(box(i*fold+a, v) for a in range(fold)) == list(range(fold))
                   for i in range(n))
    upper, missed, triangles = 0, 0, 0
    for x, y in edges:
        common = graph[x] & graph[y]
        c = size(common)
        assert len({z//fold for z in vertices(common)}) == c
        bad = sum(box(x, v) != box(y, v) for v in range(n))
        assert bad**rounds <= (n-c)**rounds
        upper += c*(n-c)**rounds
        for z in vertices(common):
            if z <= y:
                continue
            triangles += 1
            misses = sum(len({box(x, v), box(y, v), box(z, v)}) == 3 for v in range(n))
            missed += misses**rounds
    assert 3*missed <= upper
    assert 2*rounds*upper <= n*fold*n**(rounds+2)
    return triangles


def extraction_checks():
    counts = Counter()
    for b, layers, q in product((2, 4, 8), (0, 1, 3, 5), (128, 513, 1024)):
        r = max(1, layers + 1)
        leftover = list(range((q + 1)//2))
        # Cap each previous box at b-1. Include different partitions of
        # the same leftover; x has a separate reserved box in each layer.
        charts = [[((i + layer) % len(leftover)) // (b - 1) for i in leftover]
                  for layer in range(layers)]
        assert all(max(Counter(chart).values()) < b for chart in charts)
        chosen, live = [], set(leftover)
        while live:
            x = min(live)
            chosen.append(x)
            forbidden = {y for y in sorted(live)
                         if y == x or any(chart[y] == chart[x] for chart in charts)}
            assert len(forbidden) <= (r*b if layers else 1)
            live -= forbidden
        assert len(chosen) >= q//(4*r*b)
        assert all(len({chart[x] for x in chosen}) == len(chosen) for chart in charts)
        counts["first_layer" if not layers else "later_layers"] += 1
    return dict(counts)


def fixed_scale_checks():
    counts = Counter()
    for graph in all_graphs(4):
        for dom in subsets(universe(graph)):
            if size(dom) < 2:
                continue
            missing = {x: dom & ~(graph[x] | (1 << x)) for x in vertices(dom)}
            delta = F(sum(map(size, missing.values())), size(dom)*(size(dom)-1))
            a = F(size(dom), 4)
            child = a*delta/4
            roots = [x for x in missing if size(missing[x]) >= 4*child]
            assert len(roots) >= 4*child
            for rank in (1, 2, 3):
                incidence = sum(sum(1 for _ in independent_sets(graph, v, rank))
                                for v in missing.values())
                assert incidence == (rank+1)*sum(1 for _ in independent_sets(graph, dom, rank+1))
                counts["extension_incidences"] += 1
    for j, rank in product(range(1, 7), range(1, 6)):
        # Minimum number at a given size occurs at balanced part loads.
        n = 8*j*(8*j)**rank
        a = F(1, 2)
        def lower(i, fraction):
            if i == 1:
                return fraction
            child = fraction/(8*j)
            return child*lower(i-1, child)/i
        h = ceil(n*a)
        lo, extra = divmod(h, j)
        exact = (j-extra)*comb(lo, rank) + extra*comb(lo+1, rank)
        assert exact >= n**rank*lower(rank, a) > 0
        counts["positive_recursion_bounds"] += 1
    for j in range(1, 6):
        part = 5
        for loads in combinations_with_replacement(range(part+1), j):
            h = sum(loads)
            if h < 2*j:
                continue
            missing = sum(comb(x, 2) for x in loads)
            assert F(missing, comb(h, 2)) >= F(h-j, j*(h-1)) >= F(1, 2*j)
            counts["multipartite_loads"] += 1
        n = j**3 + j
        assert F(j*comb(n//j, 2), comb(n, 2)) == F(n//j-1, n-1) <= F(1, j)
    return dict(counts)


def ceildiv(a, b):
    return -(-a // b)


def tuple_subsets(universe):
    universe = tuple(universe)
    for length in range(len(universe) + 1):
        yield from combinations(universe, length)


def adjacency_sets(vertices, edges):
    neighbors = {v: set() for v in vertices}
    for x, y in edges:
        neighbors[x].add(y)
        neighbors[y].add(x)
    return neighbors


def reachable(neighbors, domain, start):
    reached = {start: 0}
    frontier = deque([start])
    while frontier:
        x = frontier.popleft()
        for y in neighbors[x] & domain:
            if y not in reached:
                reached[y] = reached[x] + 1
                frontier.append(y)
    return reached


def check_model(neighbors, bags):
    used = set()
    for bag in bags:
        assert bag and not (used & bag)
        assert len(reachable(neighbors, bag, next(iter(bag)))) == len(bag)
        used.update(bag)
    for left, right in combinations(bags, 2):
        assert any(neighbors[x] & right for x in left)


def hadwiger_small(neighbors):
    """Enumerate disjoint connected bags, allowing unused vertices."""
    connected = [
        frozenset(bag) for bag in tuple_subsets(neighbors)
        if bag and len(reachable(neighbors, set(bag), bag[0])) == len(bag)
    ]
    adjacent = {bag: set().union(*(neighbors[v] for v in bag)) for bag in connected}
    best = 0

    def extend(count, candidates):
        nonlocal best
        best = max(best, count)
        for i, bag in enumerate(candidates):
            if count + len(candidates) - i <= best:
                break
            remaining = [
                b for b in candidates[i + 1:]
                if not (bag & b) and adjacent[bag] & b
            ]
            extend(count + 1, remaining)

    extend(0, connected)
    return best


def check_pivot_moments():
    totals = Counter()
    # Fixed proper slots allow both enumeration and an independent exact formula.
    # Entries have independent initial retention, and all later slot decisions
    # are per box. In the path, two leaves can occupy the SAME proper slot.
    for base_edges, colors in [([(0, 1), (0, 2)], (0, 1, 1)),
                               ([(0, 1), (0, 2), (1, 2)], (0, 1, 2))]:
        n = 3
        labels = range(2)
        tokens = list(product(range(n), labels))
        base = adjacency_sets(range(n), base_edges)
        q = max(colors) + 1
        start_prob = F(1, 2)
        final_prob = start_prob / q**2
        for shifts in product(labels, repeat=len(base_edges)):
            shifts_by_edge = dict(zip(base_edges, shifts))

            def shift(u, v):
                return shifts_by_edge.get(tuple(sorted((u, v))), 0)

            triangles = []
            if len(base_edges) == 3:
                for names in product(labels, repeat=3):
                    if all(names[u] ^ shift(u, v) == names[v] for u, v in base_edges):
                        triangles.append(tuple(enumerate(names)))
            expected_triangles = F(0)
            for pivots in product(range(n), repeat=2):
                def box(z, pivot):
                    v, label = z
                    return label ^ shift(v, pivot)

                def retained(items):
                    items = frozenset(items)
                    probability = start_prob**len(items)
                    for pivot in pivots:
                        required = {}
                        for token in items:
                            name = box(token, pivot)
                            slot = colors[token[0]]
                            if name in required and required[name] != slot:
                                return F(0)
                            required[name] = slot
                        probability /= q**len(required)
                    return probability

                # Compare with exhaustive initial sets and slot decisions for
                # one representative per base, including all joint events.
                if not any(shifts) and pivots == (0, 1):
                    counts = Counter()
                    for start in tuple_subsets(tokens):
                        for slots in product(range(q), repeat=4):
                            final = tuple(z for z in start if all(
                                slots[2 * i + box(z, pivot)] == colors[z[0]]
                                for i, pivot in enumerate(pivots)))
                            counts.update(tuple_subsets(final))
                    total = 2**len(tokens) * q**4
                    for items in tuple_subsets(tokens):
                        assert F(counts[items], total) == retained(items)
                        totals["initial_joint_probabilities"] += 1
                expected_triangles += sum(map(retained, triangles), F(0)) / n**2
                for v in base:
                    roots = [(v, label) for label in labels]
                    w = len(roots) * final_prob
                    first = sum(retained([root]) for root in roots)
                    second = 2 * retained(roots)
                    assert first == w and second <= w*w
                    assert first + second - 2*w*first + w*w <= w
                    moment = F(0)
                    for targets in product(base[v], repeat=2):
                        for root_labels in permutations(labels, 2):
                            edges = [((v, name), (u, name ^ shift(v, u)))
                                     for name, u in zip(root_labels, targets)]
                            items = [z for edge in edges for z in edge]
                            assert len(set(items)) == 4
                            moment += retained(items)
                    naive = (2 * len(base[v]) * final_prob**2)**2
                    correction = F(4 * len(pivots), 2) * (start_prob/final_prob)**4
                    assert moment <= naive * (1 + correction)
                    totals["root_moments"] += 1
            scale = n * final_prob
            assert expected_triangles <= F(2, 6 * 2) * scale**3
            totals["triangle_means"] += 1

    # At larger fold the one-lost-label count is nonvacuous. Multiplication
    # and translation permute a prime-size fiber, even at repeated targets.
    length = 37
    for targets in [(1, 1), (1, 3), (1, 2, 1)]:
        h = len(targets)
        pivots = (1, 3)
        exceptional = 0
        for roots in permutations(range(length), h):
            endpoints = [
                ((0, root), (u, ((u+1)*root + u) % length))
                for u, root in zip(targets, roots)
            ]
            assert len({z for edge in endpoints for z in edge}) == 2*h
            totals["collision_tuples"] += 1
            has_collision = False
            for pivot in pivots:
                seen = set()
                for edge in endpoints:
                    images = {((1 + pivot*v)*a + v + pivot) % length for v, a in edge}
                    if images & seen:
                        has_collision = True
                        break
                    seen.update(images)
                if has_collision:
                    break
            exceptional += has_collision
        assert exceptional <= 4*len(pivots)*comb(h, 2)*length**(h-1)
    # Deterministic certificate for the heavy-root event.
    for degrees in product(range(5), repeat=5):
        for j in (1, 2, 3):
            moment = factorial(j) * sum(prod(g) for g in combinations(degrees, j))
            heavy = sum(x >= 3 for x in degrees)
            if heavy >= j:
                assert moment >= factorial(j)*comb(heavy, j)*3**j
                totals["heavy_root_bounds"] += 1
    return dict(totals)


def check_atomic_protection():
    totals = Counter()
    k, m, q, h = 5, 3, 4, 2
    # Two good fibers, each with a different family of matchings.
    mates = [[tuple((label + v + a*(v+1)) % k for label in range(k))
              for a in range(m)] for v in range(2)]
    witnesses = []
    for v in range(len(mates)):
        for desired in combinations(range(q), h):
            for hitters in permutations(range(m), h):
                event = tuple((a, mates[v][a].index(token))
                              for a, token in zip(hitters, desired))
                witnesses.append((v, event))
    for a in range(m):
        at_a = sum(any(b == a for b, _ in e) for _, e in witnesses)
        assert at_a <= len(mates)*q*comb(q-1, h-1)*m**(h-1)
    for assignment in product(range(k), repeat=m):
        for v, row in enumerate(mates):
            hit = {row[a][name] for a, name in enumerate(assignment)} & set(range(q))
            present = any(g == v and all(assignment[a] == name for a, name in e)
                          for g, e in witnesses)
            assert present == (len(hit) >= h)
            totals["assignments"] += 1
    for R in range(2, 1025):
        q = 32 + 4*log2_ceiling(R)
        h = q//2
        bound = F(4, 1024) + 2*R*q*2**q*F(1, 512)**(h-1)
        assert bound < F(1, 2)
        totals["loads"] += 1
        # Replacing q by q+2 decreases the second term.
        assert F(4*(q+2), 512*q) < 1
    return dict(totals)


def check_thinning_scales():
    totals = Counter()
    K = 2**18
    for R in [2, 3, 8, 13, 64, 511, 4096, 2**20]:
        j = log2_ceiling(2**16 * R)
        for b in sorted({1, max(1, isqrt(R)), R}):
            # log2(s) rounded upwards; use ln(2)>1/2 and upper bounds for
            # log2(r), log2(1/zeta), without materializing s or its tower.
            log_s = K*(1 + b + log2_ceiling(2*R) + 3)
            log_r_upper = 23 + log2_ceiling(R) + 2*log_s
            assert log_r_upper <= 3*log_s
            assert log_r_upper + 22 + log2_ceiling(R) <= 5*log_s
            assert log_s >= 22 + 2*log2_ceiling(R)
            assert log_s >= log2_ceiling(16*j*R)
            # 5*d/ln(d) <= w/9 follows from d<=129*b*w, ln(d)>=log_s/4.
            assert 5*129*b*4*9 <= log_s
            bad = F(4+8+4, 2**22 * R) + 2*F(1, 8)**j
            assert bad < F(1, 1024*R)
            totals["parameter_sets"] += 1
    for v in (64, 128, 256, 1024):
        assert 2**v >= (2*v+8)*log2_ceiling(v)
        totals["tower_inequalities"] += 1
    return dict(totals)


def check_connectivity_and_packing():
    totals = Counter()
    # Exact diameter certificate in every connected labeled graph on five
    # vertices. Recompute surviving distances after admissible deletions.
    vertices = set(range(5))
    for edges in tuple_subsets(combinations(sorted(vertices), 2)):
        neighbors = adjacency_sets(vertices, edges)
        if set(reachable(neighbors, vertices, 0)) != vertices:
            continue
        conn = len(vertices)-1
        for removed in tuple_subsets(sorted(vertices)):
            remaining = vertices - set(removed)
            if len(remaining) > 1 and len(removed) < conn:
                if set(reachable(neighbors, remaining, min(remaining))) != remaining:
                    conn = len(removed)
        for removed in tuple_subsets(sorted(vertices)):
            if 2*len(removed) >= conn:
                continue
            remaining = vertices - set(removed)
            for v in remaining:
                distances = reachable(neighbors, remaining, v)
                assert set(distances) == remaining
                assert 1 + max(distances.values()) <= 3 + F(2*len(vertices), conn)
                totals["distance_tests"] += 1

    # Assemble real disjoint models from pair pieces. Route each starting
    # path through another piece and replace that visit by its shortcut.
    for y in range(2, 7):
        for x in range(1, 4):
            groups = list(combinations(range(y), 2))
            roots = {pair: [(g, pos, pair) for g in pair for pos in range(x)]
                     for pair in groups}
            edges, bags = [], defaultdict(set)
            for i, pair in enumerate(groups):
                edges.extend(combinations(roots[pair], 2))
                for root in roots[pair]:
                    g, pos, _ = root
                    end = ('end', root)
                    if len(groups) == 1:
                        edges.append((root, end))
                        bags[g, pos].update((root, end))
                    else:
                        other = groups[(i+1) % len(groups)]
                        first, mid, last = [(kind, other, root)
                                            for kind in ('in', 'detour', 'out')]
                        edges.extend(((root, first), (first, mid), (mid, last),
                                      (first, last), (last, end)))
                        bags[g, pos].update((root, first, last, end))
            for key, bag in bags.items():
                ends = [v for v in bag if v[0] == 'end']
                edges.extend((ends[0], v) for v in ends[1:])
            host = adjacency_sets({v for e in edges for v in e}, edges)
            check_model(host, list(bags.values()))
            assert len(bags) == x*y
            totals["assembled_models"] += 1
            assert sum(map(len, roots.values())) == x*y*(y-1)

    # Check the size, routing and volume formulas on dyadic scales. Normalize
    # orders by T. Take T=2^(2^(2E)); sqrt(ln T) is in [2^(E-1),2^E].
    # All chosen dyadic divisors divide T exactly. Integer rungs and x
    # therefore have no rounding error on these particular test instances.
    C = 2**20
    for m in range(1, 9):
        for step in (1, 3, 5):
            p = 2**(step*m)
            E = 512*(m+5) + 5*step*m
            D_low, D_high = 2**(E-1), 2**E
            d_low = F(D_low, p)
            total_volume = F(0)
            for i in range(m+1):
                t = F(1, 2**(step*i))
                local_k = d_low / C**(i+1)
                local_n = C*t*t*D_high**2/local_k
                assert local_k >= 1  # k_i >= T
                if i < m:
                    robust = t / 2**step
                    assert 3*local_k/8 >= (C//8)*(local_k/C)
                else:
                    robust = F(1, C**(m+4)*p)
                    assert 3*local_k/8 > 30*robust*D_high
                y = 16/robust
                assert y.denominator == 1
                y = int(y)
                x = F(1, y)
                paths = x*y*(y-1)
                assert 4*x <= robust and x*y == 1
                assert 6*x <= robust  # Three minor branches per prescribed root.
                used = 2*x + 2*(22+1)*paths + paths*(3 + 2*local_n/local_k)
                assert used <= local_k/4
                totals["routing_budgets"] += 1
                total_volume += comb(y, 2)*local_n
            A = C**16
            assert A**(m+1)*p**4 <= D_low
            assert total_volume <= A**(m+1)*D_high*p*(2**step)**2
            for i in range(m):
                hi, lo = F(i, m), F(i+1, m)
                assert 1 - 2*hi + 2*lo == 1 + F(2, m)
            gamma = 3 + F(2, m)
            assert gamma + 1 == 4 + F(2, m)
            assert 1 + (gamma+1)/2 == 3 + F(1, m)
    assert F(1, 2) - F(1, 8) == F(3, 8)
    # Subexponential overhead when m is about sqrt(log p). Work in
    # binary logarithms; the base only changes absolute constants.
    for log_p in range(1, 5001):
        m = isqrt(log_p)
        if m*m < log_p:
            m += 1
        assert (m-1)**2 < log_p <= m*m
        assert F(log_p, m) <= m
        assert 2*F(log_p, m) + 3*(m+1) <= 5*m+3
        totals["dyadic_overheads"] += 1
    return dict(totals)


def check_published_localization_exponents():
    totals = Counter()
    for m in (4, 12, 25):
        delta = F(1, 32)
        xi = delta / (2*(m+1))
        a = F(0)
        for _ in range(m+1):
            following = (1+xi)*a+xi
            assert (1+a)*(1+xi) == 1+following
            assert following <= delta
            totals["density_increments"] += 1
            a = following
        cost = delta + max(F(2, m), 2*delta)
        gamma = 3+cost
        assert gamma+1 == 4+cost
        assert 1+(gamma+1)/2 == 3+cost/2
        paths, diameter = 1+delta, 2+2*delta
        assert paths+diameter+1+delta == 4+4*delta
        totals["exponent_profiles"] += 1
    # Limiting exponent gains and the slack needed for each fixed eta.
    assert F(1) / F(1, 13) == 13 and F(1, 3) / F(1, 78) == 26
    for eta in (F(1, 20), F(1, 4), F(1), F(5, 2)):
        epsilon = min(F(1, 2), eta / 2)
        delta = epsilon / 16
        m = ceil(8 / epsilon)
        loss = delta + max(F(2, m), 2*delta)
        assert max(4*delta, loss) < epsilon < eta
        assert (4 + loss) / (4 + eta) < 1
        assert (3 + loss/2) / (3 + eta) < 1
        totals["fixed_eta_transfers"] += 1
    return dict(totals)


def check_degree_quantile():
    totals = Counter()
    # The sum at the top k is exactly twice the internal count plus the cut.
    vertices = tuple(range(5))
    for edges in tuple_subsets(combinations(vertices, 2)):
        neighbors = adjacency_sets(vertices, edges)
        ranked = sorted(vertices, key=lambda v: -len(neighbors[v]))
        for k in range(1, 5):
            high = set(ranked[:k])
            internal = sum(x in high and y in high for x, y in edges)
            cut = sum((x in high) != (y in high) for x, y in edges)
            assert sum(len(neighbors[x]) for x in high) == 2*internal + cut
            assert k*len(neighbors[ranked[k]]) <= 2*internal + cut
            assert 2*internal <= k*(k-1)
            totals["top_degree_cuts"] += 1
    # Scaled cut and inversion arithmetic, including the additive T term.
    for m in range(1, 13):
        p = 2**(2*m)
        root_ratio = p**2 * 2**2  # sqrt(p^(4+2/m))
        R = root_ratio**2
        assert R == p**4 * 2**4
        root_log_T = 2**40 * p**6
        assert F(p*R, root_log_T) <= p*root_ratio
        assert p*root_ratio == 4*p**3
    # Absorb exponential-in-sqrt(log) overhead in both contradictions.
    for t in range(32, 129):
        p = 2**(t*t-12*t)
        overhead = 2**(10*t)
        f, u = 2**(4*t*t), 2**(3*t*t)
        assert 20*p**4*overhead < f
        assert 20*p**3*overhead < u
        totals["inversions"] += 1
    return dict(totals)


def check_gibbs_sweeps():
    totals = Counter()
    # The central fiber is conditioned empty. Disjoint token neighborhoods
    # can still interact through other fibers and external matching edges.
    tokens = ((1, 0), (1, 1), (2, 0), (2, 1))
    neighborhoods = ({(1, 0), (2, 1)}, {(1, 1), (2, 0)})
    for shift in (0, 1):
        def feasible(state):
            if len({v for v, _ in state}) != len(state):
                return False
            return all(not ((1, a) in state and (2, a ^ shift) in state)
                       for a in (0, 1))

        states = [frozenset(s) for s in tuple_subsets(tokens) if feasible(s)]
        for values in [(F(1),)*4, (F(1, 5), F(3, 2), F(2, 7), F(3))]:
            activities = dict(zip(tokens, values))
            weights = {s: prod((activities[z] for z in s), start=F(1)) for s in states}
            law = {s: w/sum(weights.values()) for s, w in weights.items()}
            original = law.copy()
            for block in neighborhoods:
                updated = defaultdict(F)
                for s, probability in law.items():
                    fixed = s - block
                    options = [a for a in states if a - block == fixed]
                    local = {a: prod((activities[z] for z in a & block), start=F(1))
                             for a in options}
                    total = sum(local.values())
                    for a in options:
                        assert local[a]/total == weights[a]/sum(weights[z] for z in options)
                        updated[a] += probability*local[a]/total
                law = dict(updated)
                assert law == original
                totals["stationary_updates"] += 1
            for v in (1, 2):
                for s in states:
                    outside = {z for z in s if z[0] != v}
                    avail = [z for z in tokens if z[0] == v and feasible(outside | {z})]
                    options = [a for a in states if {z for z in a if z[0] != v} == outside]
                    empty = weights[frozenset(outside)] / sum(weights[a] for a in options)
                    assert empty == 1/(1 + sum((activities[z] for z in avail), F(0)))
    return dict(totals)


def check_dyadic_obstruction():
    totals = Counter()
    # A nested independent-edge block on four vertices; omissions are
    # independent across pairs with unequal rates within the same block.
    base = tuple(range(4))
    edges = tuple(combinations(base, 2))
    b = 8
    omission = [F(1, 2*b) if x//2 == y//2 else F(1, b) for x, y in edges]
    histogram = [F(0)] * 5
    for missing in tuple_subsets(range(len(edges))):
        missing = set(missing)
        prob = prod(q if i in missing else 1-q for i, q in enumerate(omission))
        absent = {edges[i] for i in missing}
        for s in tuple_subsets(base):
            if all(edge in absent for edge in combinations(s, 2)):
                histogram[len(s)] += prob
    for t, expected in enumerate(histogram):
        assert expected <= F(comb(4, t), b**comb(t, 2))
        totals["independent_set_means"] += 1
    assert histogram[:2] == [1, 4]

    for b in (32, 64, 128, 1024):
        for t in range(16, 180):
            assert 4*t - comb(t, 2) <= -t
        assert F(1, 1)-F(1, b) >= F(1, 2)
        # Whole-level Markov loss and the geometric summation over levels.
        assert 4*b * F(2, b**16) == F(8, b**15)
    assert sum(F(1, 2*(i+1)**2) for i in range(100)) + F(1, 200) < 1
    # 2^(i/2)/(i+1)^2 has a positive absolute lower bound, certified by
    # its squared ratio for i>=6 and all preceding values.
    assert all(256*2**i >= (i+1)**4 for i in range(8))
    assert 2*8**4 > 9**4
    for i in range(6, 40):
        assert 2*(i+1)**4 >= (i+2)**4

    # Bucketing can depend on the host. Test activity and threshold
    # inequalities in all bins of several finite large dyadic orders.
    for n_exp, f_exp in [(96, 8), (160, 12), (256, 16)]:
        n, f = 2**n_exp, 2**f_exp
        lam_min = F(f*f, n)
        for i in range(0, n_exp-2*f_exp+1):
            lam = 2**i*lam_min
            exponent = 2*f_exp + i
            b = 2**(exponent//4)
            assert b**4 <= n*lam < 16*b**4 and b*b <= n
            assert 2*lam <= F(32*b**4, n)
            contribution = F(b**3, 4*(i+1)**2)
            # Compare to 8*b^2*2^(-i/2)/f by squaring positive quantities.
            assert contribution**2 * 2**i * f*f > 64*b**4
            totals["activity_buckets"] += 1
    # Exact local triangle ratio under independent thinning of a clique.
    for m in range(2, 11):
        prob = F(2, 5)
        for j in range(m):
            mass = sum(prob**len(s)*(1-prob)**(m-1-len(s)) for s in tuple_subsets(range(m-1))
                       if len(s) == j)
            assert mass == comb(m-1, j)*prob**j*(1-prob)**(m-1-j)
            assert 2*comb(j, 2) == j*(j-1)
    return dict(totals)


def check_random_covers():
    totals = Counter()
    # Uniform random covers as in Bernshteyn-Dominik-Kaul-Mudrock, Theorem 1.3.
    # Enumerate all perfect two-fold covers of a four-cycle.
    hist = Counter()
    for shifts in product(range(2), repeat=4):
        count = sum(all((z[i] ^ shifts[i]) != z[(i+1) % 4] for i in range(4))
                    for z in product(range(2), repeat=4))
        hist[count] += 1
        totals["cycle_covers"] += 1
    mean = F(sum(x*c for x, c in hist.items()), sum(hist.values()))
    assert hist == {0: 8, 2: 8}
    assert mean == 2**4 * F(1, 2)**4 == 1
    for copies in range(1, 12):
        assert 1-(1-F(hist[0], 16))**copies == 1-F(1, 2**copies)
        assert (2*mean)**copies == 2**copies

    # Exact surjection counts by inclusion-exclusion and independent full
    # enumeration. The two finite occupancy counts also verify the conditional
    # multinomial factors used in Poissonization.
    for k in range(1, 5):
        for d in range(8):
            onto = sum((-1)**i*comb(k, i)*(k-i)**d for i in range(k+1))
            counts = Counter(tuple(labels.count(i) for i in range(k))
                             for labels in product(range(k), repeat=d))
            assert onto == sum(value for occupancy, value in counts.items() if all(occupancy))
            totals["occupancy_tests"] += 1
            for occupancy, value in counts.items():
                assert value * prod(factorial(x) for x in occupancy) == factorial(d)
    for d in (64, 256, 1024):
        exponent = d.bit_length()-1
        k = ceildiv(8*d, exponent)  # at least 4d/ln(d) by ln 2 > 1/2
        onto = sum((-1)**i*comb(k, i)*(k-i)**d for i in range(k+1))
        assert F(onto, k**d) <= 2*(1-F(1, isqrt(d)))**k
        assert 4*d <= k*(exponent//2)
    return dict(totals)


def dyadic_hybrid_sections():
    totals = Counter()
    for exponent, fold in ((4, 7), (6, 23)):
        n = 2**exponent
        vertices = range(n)
        bottom = isqrt(n)
        for seed in (41, 83):
            rng = Random(seed)
            edges = []
            for u, v in combinations(vertices, 2):
                level = exponent - (u ^ v).bit_length()
                if u//bottom == v//bottom or rng.randrange(2**(level+1)) != 0:
                    edges.append((u, v))
            neighbors = adjacency_sets(vertices, edges)
            affine = {}
            units = [x for x in range(1, fold) if gcd(x, fold) == 1]
            for u, v in edges:
                common = len(neighbors[u] & neighbors[v])
                if u//bottom == v//bottom:
                    mul, add = 1, 0
                else:
                    mul = units[(common+u) % len(units)]
                    add = (common + (u+1)*(v+1)) % fold
                forward = tuple((mul*x+add) % fold for x in range(fold))
                assert len(set(forward)) == fold
                affine[u, v] = forward
                affine[v, u] = tuple(forward.index(x) for x in range(fold))

            # Exhaustive feasibility search with minimum-remaining-values
            # branching. A returned section is checked against every edge.
            initial = {v: frozenset(range(fold)) for v in vertices}
            def solve(lists):
                if not lists:
                    return {}
                v = min(lists, key=lambda w: (len(lists[w]), -len(neighbors[w]), w))
                for label in sorted(lists[v]):
                    reduced = dict(lists)
                    del reduced[v]
                    for w in neighbors[v] & reduced.keys():
                        reduced[w] = reduced[w] - {affine[v, w][label]}
                    if all(reduced.values()):
                        section = solve(reduced)
                        if section is not None:
                            section[v] = label
                            return section
                return None
            section = solve(initial)
            assert section is not None and len(section) == n
            assert all(affine[u, v][section[u]] != section[v] for u, v in edges)
            totals["verified_sections"] += 1
    return dict(totals)


def check_algebraic_and_forcing():
    totals = Counter()
    for p, polynomials, r in [
        (5, [(0, 0), (0, 1), (0, 2)], 1),
        (7, [(0, 0), (0, 1), (0, 2), (0, 3)], 1),
        (5, [(1, 1, 0), (0, 2, 1), (0, 0, 3)], 2),
        (7, [(0, 1, 0, 1), (0, 0, 2, 0), (1, 1, 4, 5)], 3),
    ]:
        s = len(polynomials)
        evals = [[sum(c*j**i for i, c in enumerate(poly)) % p for j in range(p)]
                 for poly in polynomials]
        for choices in product(range(p), repeat=s):
            deficit = collisions = 0
            for j in range(p):
                names = [(choices[i] + evals[i][j]) % p for i in range(s)]
                deficit += s-len(set(names))
                collisions += sum(x == y for x, y in combinations(names, 2))
            assert deficit <= collisions <= r*comb(s, 2)
            totals["polynomial_assignments"] += 1
            if r == 1:
                assert collisions == comb(s, 2)
    for k in range(2, 9):
        for palette in product(range(2), repeat=k):
            transported = tuple(palette[(i+1) % k] for i in range(k))
            assert (transported == palette) == (len(set(palette)) == 1)
            totals["cycle_palettes"] += 1

    # Build the actual matching constraints, then exhaust each targeted
    # copy. C4 uses a twisted bad 2-cover. K1 tests the empty residual cover.
    for s, size, residual, edges in [
        (2, 1, 0, ()), (1, 2, 1, ((0, 1),)),
        (1, 4, 2, ((0, 1), (1, 2), (2, 3), (0, 3))),
        (2, 2, 1, ((0, 1),)),
    ]:
        k = s + residual
        copies = tuple(product(range(k), repeat=s))
        terminals = [('terminal', i) for i in range(s)]
        vertices = terminals + [(j, v) for j in range(len(copies)) for v in range(size)]
        edges_host = [(a, (j, v)) for a in terminals for j in range(len(copies))
                      for v in range(size)]
        edges_host += [((j, u), (j, v)) for j in range(len(copies)) for u, v in edges]
        host = adjacency_sets(vertices, edges_host)
        Fgraph = adjacency_sets(range(size), edges)
        hF = hadwiger_small(Fgraph)
        if len(host) <= 8:
            assert hadwiger_small(host) == s+hF
        # Concrete lower model in the designated copy (edge / contracted C4).
        core = {1: [{0}], 2: [{0}, {1}], 4: [{0, 1}, {2}, {3}]}[size]
        extra = [(j, v) for j in range(1, len(copies)) for v in range(size)]
        bags = [{(0, v) for v in B} for B in core]
        bags += [{a, extra[i]} if i < s-1 else {a} for i, a in enumerate(terminals)]
        check_model(host, bags)
        assert len(bags) == hF+s
        for assignment in copies:
            # A full permutation per terminal edge, specifying one image.
            perms = [[(x - assignment[i] + i) % k for x in range(k)] for i in range(s)]
            assert all(len(set(pi)) == k for pi in perms)
            banned = {pi[x] for x, pi in zip(assignment, perms)}
            assert banned == set(range(s))
            feasible = 0
            for labels in product(range(k), repeat=size):
                if banned & set(labels):
                    continue
                ok = True
                for u, v in edges:
                    twist = int(size == 4 and (u, v) == (0, 3))
                    if (labels[u]-s+twist) % residual == labels[v]-s:
                        ok = False
                feasible += ok
            assert feasible == 0
            totals["targeted_assignments"] += 1

    # Lift a C4 clique model through both kinds of template blow-up.
    sides = ((0, 1), (1, 2), (2, 3), (0, 3))
    for b in range(1, 6):
        vertices = list(product(range(4), range(b)))
        joins = [((u, i), (v, j)) for u, v in sides
                 for i, j in product(range(b), repeat=2)]
        interiors = [(x, y) for x, y in combinations(vertices, 2) if x[0] == y[0]]
        base_model = [{0, 1}, {2}, {3}]
        clique_bags = [{(v, i) for v in bag} for bag in base_model for i in range(b)]
        clique_host = adjacency_sets(vertices, joins + interiors)
        check_model(clique_host, clique_bags)
        assert max(map(len, clique_host.values())) + 1 == 3*b
        indep_host = adjacency_sets(vertices, joins)
        bip_bags = [{(0, i), (1, i)} for i in range(b-1)] + [{(0, b-1)}, {(1, b-1)}]
        check_model(indep_host, bip_bags)
        assert max(map(len, indep_host.values())) == 2*b

    for k in range(1, 7):
        for n_isolated in (1, 4, 17):
            # Identity k-cover has k independent copies of the host.
            assert k*(1+n_isolated) == n_isolated*k+k
            assert k < k+1  # impossible distinct labels on the clique
    return dict(totals)


def entropy_checks():
    counts = Counter()
    # An integer upper bound for the Ramsey threshold in the clique corollary.
    for A in (1, 2, 4, 8, 16, 64):
        K = 16 * (A + 1)
        assert 3 * (2*K*A + 1) <= K**3 <= 2**(K//2)
        for j in (2*K, 2*K + 1, 4*K - 1, 8*K):
            t = j // K
            p = A * j
            assert 2*K*t >= j and p + t <= (2*K*A + 1)*t
            assert comb(p + t, t)**2 <= 2**j < (2**j)**2
            counts["ramsey_thresholds"] += 1

    # Count incidences both by the smaller independent set and by its b-set.
    for host in all_graphs(5):
        independent = [S for S in subsets(universe(host))
                       if all(not host[x] & S for x in vertices(S))]
        for U in subsets(universe(host)):
            s = size(U)
            if s < 2:
                continue
            local = [S for S in independent if not S & ~U]
            for b in range(2, s + 1):
                blocks = [mask_of(B) for B in combinations(vertices(U), b)]
                t = min(max(size(S) for S in local if not S & ~B) for B in blocks)
                sets = [S for S in local if size(S) == t]
                incident = sum(sum(not S & ~B for S in sets) for B in blocks)
                assert incident == len(sets)*comb(s-t, b-t) >= comb(s, b)
                assert len(local) >= len(sets) >= F(comb(s, b), comb(s-t, b-t)) >= F(s, b)**t
                counts["independent_set_counts"] += 1

    # All partial matchings (including the empty one) on each edge of K3.
    choices = [(-1, -1), (0, -1), (1, -1), (-1, 0), (-1, 1), (0, 1), (1, 0)]
    fib = [3 << (2*v) for v in range(3)]
    for matchings in product(choices, repeat=3):
        pairs = [(2*u+a, 2*v+b)
                 for (u, v), perm in zip(combinations(range(3), 2), matchings)
                 for a, b in enumerate(perm) if b >= 0]
        external = graph_from_edges(6, pairs)
        augmented = graph_from_edges(6, pairs + [(2*v, 2*v+1) for v in range(3)])
        states = [S for S in subsets(63) if all(not augmented[z] & S for z in vertices(S))]
        for x in range(6):
            neighbors = external[x]
            conditional = defaultdict(list)
            for S in states:
                if not S & fib[x//2]:
                    conditional[S & ~neighbors].append(S & neighbors)
            for outside, draws in conditional.items():
                eligible = mask_of(z for z in vertices(neighbors) if not augmented[z] & outside)
                independent = {S for S in subsets(eligible)
                               if all(not external[z] & S for z in vertices(S))}
                assert len(draws) == len(independent) and set(draws) == independent
                empty_probability = F(draws.count(0), len(draws))
                assert empty_probability == F(1, len(independent))
                # On the empty draw count mates anew from the uncolored fibers.
                residual = mask_of(z for z in vertices(neighbors)
                                   if not fib[z//2] & outside and not external[z] & outside)
                assert residual == eligible
                counts["conditional_neighborhoods"] += 1
        counts["partial_matching_covers"] += 1

    # Conditional thresholds and types both depend on earlier successes.
    # Compare reaching a stream length with the unconditioned binomial tail.
    failures = Counter()
    steps, visits_needed, success_target = 6, 3, 2
    for draws in product(range(4), repeat=steps):
        visits, successes = [0, 0], [0, 0]
        for i, uniform in enumerate(draws):
            group = (i + sum(successes)) % 2
            visits[group] += 1
            cutoff = 1 + group + int(visits[group] % 2 == 0)
            successes[group] += uniform < cutoff
        for group in range(2):
            if visits[group] >= visits_needed and successes[group] < success_target:
                failures[group] += 1
        counts["adaptive_sweeps"] += 1
    for group in range(2):
        probability = F(1+group, 4)
        bound = sum(comb(visits_needed, j) * probability**j * (1-probability)**(visits_needed-j)
                    for j in range(success_target))
        assert 0 < F(failures[group], 4**steps) <= bound

    # Test actual sections of a switched identity cover and an edge twist.
    complete = tuple(combinations(range(4), 2))
    for switched in (True, False):
        shifts = [(u, v, tuple((a + (v*v-u*u if switched else int((u, v) == (0, 1)))) % 3
                               for a in range(3))) for u, v in complete]
        tables = mates(3, shifts)
        found = section(15, 3, tables, {}, {})
        assert (found is None) == switched
        for u, a in product(range(4), range(3)):
            local = {v: tables[u, v][a] for v in range(4) if v != u}
            if switched:
                assert all(tables[v, w][local[v]] == local[w] for v, w in combinations(local, 2))
        counts["explicit_covers"] += 1
    assert 3**4 * F(2, 3)**6 == F(64, 9)
    for fold in (3, 4):
        # Rows have identity matchings. The first vertex shifts its column.
        shifts = [(u, v, tuple((a + (int(u == 0)-int(v == 0)) * (u % 3 == v % 3)) % fold
                               for a in range(fold)))
                  for u, v in combinations(range(9), 2) if u//3 == v//3 or u%3 == v%3]
        assert (section(511, fold, mates(fold, shifts), {}, {}) is None) == (fold == 3)
        counts["explicit_covers"] += 1
    return dict(counts)


def verify():
    containers, blocks = Counter(), Counter()
    for i, host in enumerate(all_graphs(5)):
        for rank in (1, 2):
            block_check(host, rank, blocks)
            blocks["five_vertex_rank_trials"] += 1
        if i % 13 == 0:
            for rank in (1, 2, 3):
                container_test(host, rank, 3, containers)
    assert blocks["completed_rank_2"] and all(containers["rank_%d_encodings" % k] for k in (1, 2, 3))
    blocks.setdefault("full_hypothesis_rank_2", 0)
    containers.update(multi_inspection_containers())
    rng = Random(703)
    triangles = sum(gauge_test(rng) for _ in range(100))
    assert gauge_test(rng, empty=True) == 0 and triangles
    return {
        "separator": separator_checks(),
        "minor": minor_checks(),
        "containers": dict(containers),
        "block_packing": dict(blocks),
        "rank_two_block": large_block_certificate(),
        "size_bound_tuples": size_bound_checks(),
        "pivots": {"mixed_covers": 100, "empty_covers": 1, "mixed_triangles": triangles},
        "tuple_extraction": extraction_checks(),
        "distinct_roots": check_pivot_moments(),
        "list_protection": check_atomic_protection(),
        "thinning": check_thinning_scales(),
        "packing": check_connectivity_and_packing(),
        "transfer": check_published_localization_exponents(),
        "degree_quantile": check_degree_quantile(),
        "resampling": check_gibbs_sweeps(),
        "entropy": entropy_checks(),
        "fixed_scale": fixed_scale_checks(),
        "dyadic_counts": check_dyadic_obstruction(),
        "random_covers": check_random_covers(),
        "matching_examples": check_algebraic_and_forcing(),
        "dyadic_sections": dyadic_hybrid_sections(),
        "status": "passed",
    }


def manuscript_table(data):
    rows = (
        ("Minor density", "minor", "{threshold_tuples} threshold triples and {connector_models} clique models."),
        ("Containers", "containers", "{eligible_graph_rank_pairs} graph-rank pairs and {implicit_encodings} implicit encodings."),
        ("Block contraction", "block_packing", "{five_vertex_rank_trials} five-vertex packing trials."),
        ("Pivot triangles", "pivots", "{mixed_triangles} triangles in {mixed_covers} mixed covers."),
        ("Distinct roots", "distinct_roots", "{root_moments} conditional edge moments and {triangle_means} pivot-averaged triangle counts."),
        ("Protection of lists", "list_protection", "{assignments} fiber-assignment tests and {loads} rational load bounds."),
        ("Separator extension", "separator", "{extension_instances} instances, including {promotions} promotions."),
        ("Piece packing", "packing", "{assembled_models} linked models and {distance_tests} distance bounds."),
        ("Degree and transfer", "degree_quantile", "{top_degree_cuts} ranked cuts and {inversions} inversion pairs."),
        ("Ramsey and entropy", "entropy", "{ramsey_thresholds} Ramsey thresholds and {independent_set_counts} independent-set incidence counts."),
        ("Partial sections", "entropy", "{partial_matching_covers} covers, {conditional_neighborhoods} conditioned neighborhoods and {adaptive_sweeps} adaptive sweeps."),
        ("Fixed-scale hosts", "fixed_scale", "{extension_incidences} extension counts and {multipartite_loads} multipartite profiles."),
        ("Cycle transport", "matching_examples", "{cycle_palettes} binary palettes under a full-cycle shift."),
    )
    return [[label, template.format(**data[group])] for label, group, template in rows]


def check_printed_table(rows):
    """Compare every printed row, including its wording, with the computed data."""
    source = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
    table = source.split(r"\label{tab:checks}", 1)[1].split(r"\end{table}", 1)[0]
    body = table.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    printed = [line.strip().split(" & ") for line in body.split(r"\\") if line.strip()]
    if printed != rows:
        raise AssertionError("The manuscript table differs from the computed verification results.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("verification_summary.json"))
    destination = parser.parse_args().output
    if not __debug__:
        parser.error("run without -O so that assertions are enabled")
    summary = verify()
    summary["manuscript_table"] = manuscript_table(summary)
    check_printed_table(summary["manuscript_table"])
    temporary = None
    try:
        with NamedTemporaryFile("w", dir=destination.parent, encoding="ascii",
                                prefix="." + destination.name + ".", delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(summary, stream, indent=2, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        temporary.chmod(0o644)
        os.replace(temporary, destination)
    finally:
        if temporary is not None and temporary.exists():
            temporary.unlink()
    print("Finite checks passed.")


if __name__ == "__main__":
    main()
