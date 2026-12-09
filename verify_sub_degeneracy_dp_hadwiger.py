#!/usr/bin/env python3
"""Finite checks for Proper correspondence coloring below the degeneracy scale.

Run with Python 3.8 or later. All probabilities and comparisons are exact.
A graph is a tuple of open neighborhoods stored as integer bit sets.
"""

import argparse
import json
import os
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb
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
    # below by 1+H^2. The pair-miss comparison uses u <= 2^-6.
    for B, v, multiplier in product((F(1, 2), F(1), F(5)), (F(1), F(1, 4), F(1, 32)), (1, 2, 9)):
        H = multiplier * 10**4 * (B + 1) / v
        ell = ceil(v * H / (64 * (B + 1)))
        assert ell <= v*H/(32*(B+1)) and v*(1 + H*H) >= 100*ell
        assert (1000*(B+1)/v)**2 >= 6
        assert 2*ell + ell**2 <= 3*ell**2  # 2^(ell+ell^2/2) <= u^(-ell^2/4)
        assert (1000*(B+1)/v*ell)**2 >= 40*H*H
        assert v/(16*ell) > B/H
        counts["threshold_tuples"] += 1
    for ell in range(1, 13):
        for m in range(100*ell, 100*ell + 33):
            # Worst retained order for u <= 1/64.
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


def triangle_free(graph):
    return all(not (graph[x] & graph[y]) for x in range(len(graph)) for y in vertices(graph[x]))


def sampler_test(graph, counts):
    if not triangle_free(graph):
        return
    counts["triangle_free_graphs"] += 1
    lam = F(1, 4 * max(1, max(map(size, graph))))
    for x in range(len(graph)):
        Nx = graph[x] | (1 << x)
        assert (1-lam)**size(Nx) >= F(1, 2)
        for y in vertices(graph[x]):
            Ny = graph[y] | (1 << y)
            assert Nx & Ny == (1 << x) | (1 << y)
            pad = F(1, 2)/(1-lam)**size(Ny)
            assert (1-lam)**size(Ny & ~Nx)*pad == F(1, 2)/(1-lam)**2
            counts["oriented_neighborhood_pairs"] += 1


def sampler_space(graph, counts, *, star=False):
    """Integrate unused coins and enumerate every activation and effective pad.

    Ordinary rows include outcomes killing the root. Forced rows draw free
    coins directly. In both chains stop the comparison at the first failed trim.
    """
    full = universe(graph)
    D = max(1, max(map(size, graph)))
    rounds = (4*D).bit_length()
    roots = range(len(graph))
    if star:
        # On the nine-leaf star all permutations fixing its center preserve
        # the kernel. Enumerate labelled rows, then lump next states by orbit.
        assert len(graph) == 10 and graph[0] == full ^ 1 and all(v == 1 for v in graph[1:])
        D, rounds, roots = 16, 4, (0,)

    def representative(live):
        return (1 << size(live)) - 1 if star else live

    def trim(live, bound):
        return mask_of(x for x in vertices(live) if size(graph[x] & live) <= bound)

    @lru_cache(None)
    def row(live, i, forced):
        bound = F(4*D, 2**i)
        lam = 1/(4*bound)
        passed = trim(live, bound)
        closed = {v: (graph[v] & passed) | (1 << v) for v in vertices(passed)}
        pads = {v: F(1, 2)/(1-lam)**size(neighborhood) for v, neighborhood in closed.items()}
        assert all(0 < p <= 1 for p in pads.values())
        fixed = 0 if forced < 0 else 1 << forced
        active_domain = passed if forced < 0 else passed & ~closed[forced]
        dist = defaultdict(F)
        for active in subsets(active_domain):
            prob = lam**size(active)*(1-lam)**size(active_domain ^ active)
            safe = mask_of(v for v in vertices(passed) if not active & closed[v])
            assert safe & fixed == fixed
            for kept in subsets(safe & ~fixed):
                mass = prob
                for v in vertices(safe & ~fixed):
                    mass *= pads[v] if kept >> v & 1 else 1-pads[v]
                if mass:
                    dist[kept | fixed] += mass
        assert sum(dist.values()) == 1
        return dict(dist)

    for root in roots:
        bit = 1 << root
        failure, added = F(0), F(0)
        ordinary, forced = {full: F(1)}, {full: F(1)}
        A = F(1)
        for i in range(rounds):
            bound = F(4*D, 2**i)
            lam = 1/(4*bound)
            next_A = A/(2*(1-lam)**2)
            passes = [v for v in sorted(forced) if trim(v, bound) & bit]
            assert set(ordinary) == set(forced)
            assert sum(ordinary[v] for v in passes) == sum(forced[v] for v in passes)/2**i
            counts["round_identities"] += 1
            new_ord, new_force = defaultdict(F), defaultdict(F)
            for live in sorted(forced):
                assert ordinary[live] == forced[live]/2**i
                if live not in passes:
                    counts["positive_mass_trim_failures"] += 1
                    failure += forced[live]
                    continue  # normalized value freezes on this atom
                after_trim = trim(live, bound)
                added += ordinary[live]*lam*(1-lam)**size(graph[root] & after_trim)
                natural = row(live, i, -1)
                conditional = row(live, i, root)
                assert {v: 2*p for v, p in natural.items() if v & bit} == conditional
                drift = sum(p*size(graph[root] & v)/next_A for v, p in conditional.items())
                old = size(graph[root] & live)/A
                assert drift <= old
                counts["conditional_drift_states"] += 1
                if drift < old:
                    counts["strict_drifts"] += 1
                for v, p in natural.items():
                    if v & bit:
                        new_ord[representative(v)] += ordinary[live]*p
                for v, p in conditional.items():
                    new_force[representative(v)] += forced[live]*p
            ordinary, forced, A = new_ord, new_force, next_A
        if star:
            assert 2**rounds <= D and 0 < failure <= F(1, 2)
            assert added >= F(rounds, 64*D)
        counts["rooted_experiments"] += 1
    row.cache_clear()


def slack_checks():
    counts = Counter()
    for m in (10**8, 10**8 + 1, 10**10):
        eps, z = F(10**8, m), F(1, m**10)
        # s >= m^3, mu >= eps*m^3/256. Compare exact upper losses.
        assert eps*m**3/256 >= 4
        assert 4/(eps*m**3) + 24*z + 1024/(eps*m**3) < eps**2/100
        incident = 2*(eps**2/100)/eps + 4*(eps**2/100)/eps**2
        assert incident <= F(6, 100) and 1-2*incident >= F(1, 2)
        assert z/2 + z + z <= 4*z and 4*(4*z) + 8*z == 24*z
        counts["deficiency_and_weight_tuples"] += 1
    for R, s0, m in product((2, 5), (8, 32), (3, 10)):
        n = 4*R*m**10*(1+s0)**(2*R+1)
        assert F(sum(s0**(ell+1) for ell in range(1, 2*R+1)), n) <= F(1, m**10)
        counts["path_loss_tuples"] += 1
    for fold, p, z in product((8, 32, 80), (F(1, 3), F(3, 4)), (F(0), F(1, 100))):
        # Mix an empty fiber with a binomial fiber to introduce dependence.
        law = [(1-z)*comb(fold, x)*p**x*(1-p)**(fold-x) for x in range(fold+1)]
        law[0] += z
        mean = fold*p
        assert sum(x*l for x, l in enumerate(law)) == (1-z)*mean
        assert sum(x*(x-1)*l for x, l in enumerate(law)) <= mean**2
        assert sum((x-mean)**2*l for x, l in enumerate(law)) <= mean+2*z*mean**2
        assert sum(l for x, l in enumerate(law) if x < mean/2) <= 4/mean+8*z
        counts["width_distributions"] += 1
    return dict(counts)


def tower_checks():
    counts = Counter()
    for e in (40, 41, 64, 100, 256, 512):
        U = 1 << e
        assert 32*U**12 <= U**14 and 1000*U**16 <= U**18 and 16*U**36 <= U**37
        logX = 10*(U**14+1)*(40 + 52*e)
        log_inner = (U**14+2)*(2 + logX)
        assert logX <= U**17 and log_inner <= U**33 and 1 + 33*e <= U
        # W=E_3(U) >= 2^U. Bound each polynomial prefactor before
        # absorbing it in W. The fourth power contributes at most W^12.
        assert log2_ceiling(6*U**28) <= U and log2_ceiling(16*U**18) <= U
        assert log2_ceiling(64*U**16) <= U and 20*e <= U  # W^20 <= 2^W
        # Replace log2(W) by H. The upper expressions below are affine
        # in H, of slope at most four. Test both the intercept and slope.
        def step_log(H):
            d_plus = H + 3 + 28*e
            t0 = 1 + 4*(4 + d_plus + 18*e)
            addends = max(t0, log2_ceiling(3+11*e), e, 0) + 2
            q = 1 + 4 + e + 14*e + addends
            return max(q + e, d_plus + 1)
        assert step_log(U) <= 20*U and step_log(U+1)-step_log(U) == 4
        # 4U^2(1+W)^U <= 2^(2^W) for W>=2^U: use
        # log2(1+W)<=W, U<=W and 2+2log2(U)+UW <= 2W^2 <= 2^W.
        assert 2 + 2*e <= U*U and 1 + 2*e <= U
        counts["height_envelopes"] += 1
    for m in (10**8, 10**8 + 1, 2**32, 10**12):
        k = m**13
        rlog = 10*log2_ceiling(m) + 4*k + 20  # r <= 2^rlog
        assert 4 + rlog < 8*k  # 10r+20+log* r <= 16r
        assert log2_ceiling(4*k+5) <= 4*k+20 and 4*k+20 >= 40
        assert 4*16+2 <= 10*16+20 and 4 < 10  # affine heights for r>=16
        counts["inversion_tuples"] += 1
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


def verify():
    containers, blocks, neighborhoods = Counter(), Counter(), Counter()
    for i, graph in enumerate(all_graphs(5)):
        for rank in (1, 2):
            block_check(graph, rank, blocks)
            blocks["five_vertex_rank_trials"] += 1
        sampler_test(graph, neighborhoods)
        if i % 13 == 0:
            for rank in (1, 2, 3):
                container_test(graph, rank, 3, containers)
    assert blocks["completed_rank_2"] and all(containers["rank_%d_encodings" % k] for k in (1,2,3))
    blocks.setdefault("full_hypothesis_rank_2", 0)
    containers.update(multi_inspection_containers())
    rng = Random(703)
    triangles = sum(gauge_test(rng) for _ in range(100))
    assert gauge_test(rng, empty=True) == 0 and triangles
    spaces = Counter()
    graphs = [g for g in all_graphs(3) if triangle_free(g)]
    graphs += [graph_from_edges(4, e) for e in
               ([(0,1),(1,2),(2,3)], [(0,1),(1,2),(2,3),(3,0)],
                [(0,1),(0,2),(0,3)], [(0,1),(2,3)])]
    for graph in graphs:
        sampler_space(graph, spaces)
    assert spaces["positive_mass_trim_failures"] and spaces["strict_drifts"]
    star = Counter()
    sampler_space(graph_from_edges(10, [(0, v) for v in range(1, 10)]), star, star=True)
    return {
        "sampler_star": dict(star),
        "separator": separator_checks(), "minor": minor_checks(),
        "containers": dict(containers), "block_packing": dict(blocks),
        "rank_two_block": large_block_certificate(), "size_bound_tuples": size_bound_checks(),
        "pivot_layers": {"mixed_covers": 100, "empty_covers": 1, "mixed_triangles": triangles},
        "tuple_extraction": extraction_checks(), "sampler_neighborhoods": dict(neighborhoods),
        "sampler_probability_spaces": dict(spaces), "cleaning_and_completion": slack_checks(),
        "tower_height": tower_checks(), "fixed_scale": fixed_scale_checks(),
        "status": "passed",
    }


def manuscript_table(data):
    """Give the printed table and the structured counters the same source."""
    rows = (
        ("Separator retention", "separator",
         "{four_vertex_graphs} four-vertex graphs and {clique_retention_examples} clique "
         "witnesses."),
        ("Separator extension", "separator",
         "{extension_instances} instances, {separations} cuts, {connected_prefixes} "
         "connected prefixes, {promotions} promotions."),
        ("Prefix inequality", "separator",
         "{prefix_budgets} admissible ban profiles."),
        ("Dense minors", "minor",
         "{threshold_tuples} threshold triples, {connector_budgets} connector budgets, "
         "{connector_models} models."),
        ("Explicit containers", "containers",
         "{eligible_graph_rank_pairs} graph-rank pairs. Ranks one, two and three give "
         "{rank_1_encodings}, {rank_2_encodings} and {rank_3_encodings} encodings."),
        ("Implicit containers", "containers",
         "{implicit_encodings} encodings, including {two_links_in_one_run} with two links "
         "in one run."),
        ("Five-vertex blocks", "block_packing",
         "{five_vertex_rank_trials} trials. Ranks one and two give {completed_rank_1} and "
         "{completed_rank_2} completed packings."),
        ("Good nonwinning blocks", "block_packing",
         "{full_hypothesis_rank_1} at rank one and {full_hypothesis_rank_2} at rank two on "
         "five vertices."),
        ("Rank-two example", "rank_two_block",
         "{order} vertices, {bags} disjoint bags, least eigenvalue {least_eigenvalue} in "
         "the missing graph."),
        ("Size bound (3)", "",
         "{size_bound_tuples} parameter triples."),
        ("Pivot partitions", "pivot_layers",
         "{mixed_covers} mixed covers with {mixed_triangles} triangles, plus {empty_covers} "
         "empty cover."),
        ("Separated tuples", "tuple_extraction",
         "{first_layer} first-layer and {later_layers} later-layer instances."),
        ("Neighborhood overlaps", "sampler_neighborhoods",
         "{triangle_free_graphs} triangle-free graphs and {oriented_neighborhood_pairs} "
         "oriented adjacent pairs."),
        ("Survival identity", "sampler_probability_spaces",
         "{rooted_experiments} rooted experiments and {round_identities} round identities."),
        ("Conditional drift", "sampler_probability_spaces",
         "{conditional_drift_states} passing states, {strict_drifts} strict drifts, "
         "{positive_mass_trim_failures} positive-mass failing states."),
        ("Nine-leaf star", "sampler_star",
         "{rooted_experiments} root, {round_identities} round identities, "
         "{conditional_drift_states} passing states, {positive_mass_trim_failures} "
         "positive-mass failing state."),
        ("Cleaning and completion", "cleaning_and_completion",
         "{deficiency_and_weight_tuples} deficiency and weight tests, {path_loss_tuples} "
         "path bounds, {width_distributions} width distributions."),
        ("Height bound (6)", "tower_height",
         "{height_envelopes} step envelopes and {inversion_tuples} inversion tests."),
        ("Fixed scales", "fixed_scale",
         "{extension_incidences} extension counts, {positive_recursion_bounds} positive "
         "recursion bounds, {multipartite_loads} part-load profiles."),
    )
    return [[label, template.format(**(data[group] if group else data))]
            for label, group, template in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("verification_summary.json"))
    destination = parser.parse_args().output
    if not __debug__:
        parser.error("run without -O so that assertions are enabled")
    summary = verify()
    summary["manuscript_table"] = manuscript_table(summary)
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
