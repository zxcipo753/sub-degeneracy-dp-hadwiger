# Proper correspondence coloring below the degeneracy scale for graphs with excluded clique minors

Qian Peng (corresponding author) and Peiwei Wu · 10 December 2026 · v2.1.0

[Manuscript](sub_degeneracy_dp_hadwiger.pdf) · [LaTeX source](main.tex) · [Zenodo version DOI 10.5281/zenodo.25041014](https://doi.org/10.5281/zenodo.25041014) · [All versions](https://doi.org/10.5281/zenodo.25026791)

## Results

Let $h(G)$ be the Hadwiger number, $D(T)=T\sqrt{\ln T}$ and $u(t)=\ln(\max\{e,\log^*t\})$, where the iterated logarithm has base two.

1. **Small order.** An $n$-vertex graph with $h(J)\le Bn/\sqrt{\ln n}$ satisfies $\chi_{\mathrm{DP}}(J)=O_B(n/u(n))$. For a cover of fold $L$ and $\Delta(J)\le M\le n$, write $R=n/L$ and $b=M/L$. When $R\ge2$ and $b\ge1$, the condition $u(n)\ge C_B(1+b+\ln R)$ suffices for a proper section. Counting edges at distinct colors of a fiber controls the high-degree colors lost in thinning. The remaining triangle-free cover can be colored after the exceptional fibers have been assigned labels.
2. **Arbitrary order.** For each fixed $\eta>0$, every graph with $h(G)<T$, $T\ge3$, satisfies $\chi_{\mathrm{DP}}(G)=O_\eta(D(T)/u(T)^{1/(3+\eta)})$. Packing pieces by minor order gives a general transfer exponent $1/(4+\eta)$. Precoloring the highest-degree vertices and using the degree-sensitive bound gives $1/(3+\eta)$. The proof uses published density and linkage theorems, with the separator and packing arguments given in the manuscript.
3. **Local entropy and growing cliques.** For a color $x$, let $D_x$ be its external cover neighborhood. If $\ln i(H[U])\ge\eta(\ln |U|)^2$ whenever $U\subseteq D_x$ and $|U|\ge e^{\sqrt{\ln n}}$, then lists of size $C_\eta n/\sqrt{\ln n}$ suffice. This gives $\chi_{\mathrm{DP}}(J)=O_D(n/\sqrt{\ln n})$ for every host with $\omega(J)\le D\sqrt{\ln n}$. The local entropy criterion also follows from Dvořák and Yepremyan (Theorem 2.2), with an independent proof in the appendix. The same scale follows from a fixed positive missing-edge density on neighborhood subsets down to size $e^{\sqrt{\ln n}/4}$. In an uncolorable cover of fold $k=\omega(n/\sqrt{\ln n})$, some fiber has all but $o(k)$ colors each in a coherent matching clique of size $\omega(\sqrt{\ln n})$.
4. **Fixed-scale missing edges.** Positive missing-edge density on every fixed positive order fraction gives $\chi_{\mathrm{DP}}(J)=o(n)$ uniformly. A diagonal family of balanced complete multipartite graphs has this coloring conclusion although its whole-graph missing fraction tends to zero.

The small-order exponent rises from $1/13$ to $1$. At arbitrary order the change from $1/(78+\eta)$ to $1/(3+\eta)$ gives a factor of 26 in the limiting exponent as $\eta$ tends to zero. The unrestricted linear bound in the excluded clique-minor order remains open. [v1.0.0](https://doi.org/10.5281/zenodo.25026792) · [v2.0.0](https://doi.org/10.5281/zenodo.25034384) · [v2.0.1](https://doi.org/10.5281/zenodo.25036553) · [Small-witness reduction](https://doi.org/10.5281/zenodo.25023309)

## Reproduce the finite checks

From the repository root, run the standard-library verifier with Python 3.8 or later. It compares every row of the manuscript's verification table with its computed data before writing the JSON. The checks use exact integers, rational probabilities and fixed seeds for the finite examples. The manuscript supplies the asymptotic proofs. [Program](verify_sub_degeneracy_dp_hadwiger.py) · [Results](verification_summary.json)

```sh
PYTHONHASHSEED=17 python3 -W error verify_sub_degeneracy_dp_hadwiger.py
PYTHONHASHSEED=913 python3 -W error verify_sub_degeneracy_dp_hadwiger.py --output /tmp/dp_verification_913.json
cmp verification_summary.json /tmp/dp_verification_913.json
```

## Build the manuscript

Tectonic 0.17.0 builds the manuscript, including its diagram and verification table, from the single TeX source.

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic -X compile main.tex --keep-logs
mv main.pdf sub_degeneracy_dp_hadwiger.pdf
rm main.log
shasum -a 256 -c SHA256SUMS.txt
```

The manifest covers all eight release files. The license is Creative Commons Attribution 4.0 International. [Checksums](SHA256SUMS.txt) · [License](LICENSE) · [Zenodo metadata](.zenodo.json)
