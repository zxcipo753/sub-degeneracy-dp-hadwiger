# Proper correspondence coloring below the degeneracy scale for graphs with excluded clique minors

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. Preprint, December 10, 2026. Release v1.0.0. [Manuscript](sub_degeneracy_dp_hadwiger.pdf) | [TeX source](main.tex) | [Citation](CITATION.cff)

## Results

Write $h(G)$ for the Hadwiger number, $D(T)=T\sqrt{\ln T}$, and $\log^*$ for the base-two iterated logarithm. Unsubscripted logarithms are natural. For every fixed $\eta>0$, every graph with $h(G)<T$ satisfies

$$
\chi_{\mathrm{DP}}(G)=O_\eta\!\left(\frac{D(T)}{(\log(\log^*T))^{1/(78+\eta)}}\right)=o(D(T)).
$$

The bound is for proper correspondence coloring at arbitrary order and maximum degree. Its small-order input gives $\chi_{\mathrm{DP}}(J)=O_B(n/(\log(\log^* n))^{1/13})$ whenever $h(J)\le Bn/\sqrt{\ln n}$. Contracting connected sets in disjoint random blocks supplies independent sets. Transversal boxes and a local sampler then produce mutually compatible pairs of entries in most fibers. The remaining fibers are colored from their original lists.

Theorem 3 includes the separator extension, packing proof and quantitative transfer from the earlier Peng-Wu paper. The packing uses published density and linkage theorems. [Small-witness reduction, Zenodo](https://doi.org/10.5281/zenodo.25023309)

Theorem 4 gives uniform sublinear correspondence colorability for families with positive missing-edge density on every fixed positive order fraction. A diagonal family of balanced complete multipartite graphs shows that the condition is sufficient but can fail even when the correspondence chromatic ratio tends to zero. The manuscript also identifies the tower-height loss and the obstacle to an online correspondence version.

## Reproduce the finite checks

Use Python 3.8 or later from the repository root. The verifier uses the standard library, a fixed random seed for the mixed covers, and integer or rational comparisons. It atomically replaces the output only after all assertions pass. [Verification program](verify_sub_degeneracy_dp_hadwiger.py) | [Exact counts](verification_summary.json)

```sh
PYTHONHASHSEED=17 python3 -W error verify_sub_degeneracy_dp_hadwiger.py
PYTHONHASHSEED=913 python3 -W error verify_sub_degeneracy_dp_hadwiger.py --output /tmp/verify_913.json
cmp verification_summary.json /tmp/verify_913.json
```

The text of Table 2 is reproduced in the JSON under `manuscript_table`. These include state-by-state enumeration of ordinary and forced sampler transitions, actual failed trims, container decoding, connected packings, and exact exponent comparisons for the size and height bounds. The manuscript proves the asymptotic estimates analytically.

## Build the manuscript

The diagram and tables are typeset from the single TeX source. With Tectonic 0.17.0 the release build is

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic -X compile main.tex --keep-logs
mv main.pdf sub_degeneracy_dp_hadwiger.pdf
rm main.log
shasum -a 256 -c SHA256SUMS.txt
```

The manifest covers the eight other release files. The deposit metadata selects the manuscript PDF as the preview. [Checksums](SHA256SUMS.txt) | [Zenodo metadata](.zenodo.json)

The manuscript and accompanying files are available under Creative Commons Attribution 4.0 International. [License](LICENSE)
