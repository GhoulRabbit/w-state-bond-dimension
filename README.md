# The translation-invariant bond dimension of the W state

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0, 26 December 2026

[Paper](paper.pdf) · [XeLaTeX source](paper.tex) · [Lean](lean/Paper112.lean) · [Axiom report](lean/verification-4.37.1.json) · [First edition](https://github.com/GhoulRabbit/w-state-bond-dimension/tree/v1.0)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/w-state-bond-dimension/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/w-state-bond-dimension/tree/5a7151c62ff9a55727393d91ae9daa32a5d28cec). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Dimension and fluctuations

The maximal W-state length at bond dimension D ≥ 2 is D(D−1)+1. We determine the nonnegative minimum at every sufficiently large length and the limiting law of the excess over √n. Includes Lean proofs.

At bond dimension 100 the sharp largest length is 9,901. At n = 9,902 even allowing an arbitrary vacuum amplitude does not suffice. The result about maximum length is exact for complex matrices. The finite formula in Theorem 4.1 determines the minimum with entrywise nonnegative matrices.

Version 2 adds the classification by two lengths, the limiting law, convergence of the moments, a lower bound for exceptional fluctuations, the strengthened Dicke bound and the sharp isolation theorem for general marked blocks. The latter uses the greedy row method of [Yi Yu](https://doi.org/10.5281/zenodo.25127616). The first version remains available under its original tag.

## Reproducing the proofs

See the [Lean guide](lean/README.md) for the pinned environment, clean build and per-declaration audit. The release contains 95 Lean modules. [Paper112.lean](lean/Paper112.lean) imports the mathematical statements. [Verify112.lean](lean/Verify112.lean) requests 55 axiom reports. The [verification record](lean/verification-4.37.1.json) lists the source hashes, dependency order and reported axioms.

- [Complex length](lean/WMain.lean) and [the sharp obstruction](lean/WSharp.lean) cover arbitrary complex matrices. The proof allows the all-zero amplitude to vary.
- [Nonnegative minimum](lean/WNonnegative.lean) covers both equivalences, the finite minimization and attainment by binary matrices.
- [Weights](lean/WStrong.lean) includes the improved length bound for weight states and Dicke states.
- [Counting](lean/WFrequency.lean) covers the density estimate. [Large gaps](lean/WFluctuations.lean) proves an excess of at least (n log n)^(1/4)/24 infinitely often.

The general marked-block result in Section 2.5, the sharper logarithmic lower bound in Section 4.3, the limiting law, moments and tail estimates are proved on paper. The local Lean development gives 3 ≤ d(6) ≤ 4. The paper independently reproves the known six-site obstruction. The reference for its earlier machine proof is in the paper.

Compile paper.tex three times with XeLaTeX, Times New Roman and TeX Gyre Termes Math. Running `node check.cjs` reproduces the [finite checks](checks.txt) from the first edition. [Original checksums](https://github.com/GhoulRabbit/w-state-bond-dimension/blob/5a7151c62ff9a55727393d91ae9daa32a5d28cec/SHA256SUMS) covers the paper, source, web page and verification files.

## Problem and version links

[Klimov, Sengupta and Biamonte, Problems 4–6](https://arxiv.org/pdf/2306.16456v2#page=17) · [Paper page](https://ghoulrabbit.github.io/w-state-bond-dimension/) · [Version 2.0](https://github.com/GhoulRabbit/w-state-bond-dimension/tree/v2.0) · [Citation](CITATION.cff)

How large must the matrices be in an exact translation-invariant periodic matrix product representation of the W state? For complex matrices the sharp upper limit on length permits an arbitrary vacuum amplitude. Both the complex and nonnegative minima are asymptotic to √n. For all sufficiently large n the nonnegative minimum is the least max(p,b) over n = b + qp with p ≥ 2, 0 ≤ q < b and gcd(p,b) = 1. Binary matrices attain it. After subtracting √n and scaling by n^(1/4), the excess has a limiting law with convergence of all positive moments and a three-term logarithmic tail expansion.

W 态的平移不变周期矩阵积表示最少需要多大的键维？复矩阵与非负矩阵的最小维数均渐近于 √n。对所有充分大的 n，非负最小值由有限个整数周期精确确定，且可由零一矩阵达到。第二版还证明了超出 √n 部分的极限分布、全部正阶矩收敛与三项上尾渐近。

Zirun Nie. The translation-invariant bond dimension of the W state. Preprint, version 2.0, 26 December 2026. https://github.com/GhoulRabbit/w-state-bond-dimension/tree/v2.0
