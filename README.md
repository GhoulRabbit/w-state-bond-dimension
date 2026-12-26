# The translation-invariant bond dimension of the W state

Zirun Nie · Qiuzhen College, Tsinghua University · Version 1.0, 26 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Checksums](SHA256SUMS)

For every D ≥ 2 the longest W state represented by a periodic translation-invariant matrix product of bond dimension D has D(D−1)+1 sites. At all lengths the minimum dimension is asymptotic to √n.

Earlier results include [the seven-site example and the extremal construction](https://www.trureturing.org/research/klimov-2023-w-state-ti-mps-bond-dimension/) and [the all-length upper bound by ryanhumesg](https://github.com/lean4human/L4H-20261211-043006-E074-SublinearBondDimensionForTheWState/pull/2). We prove the matching length obstruction for arbitrary complex matrices and the leading constant at all lengths.

## Verification

Compile paper.tex with XeLaTeX until the references stabilize. The fonts are Times New Roman and TeX Gyre Termes Math. The paper gives mathematical proofs. This version does not include a Lean formalization.

Running `node check.cjs` with Node.js reproduces [the construction checks](checks.txt), including 27,911 exact word traces and tests of the period selection inequalities. The sharp lower bound is proved in Section 2.

## Problem and version links

[Klimov, Sengupta and Biamonte, Problems 4–6](https://arxiv.org/pdf/2306.16456v2#page=17) · [Paper page](https://ghoulrabbit.github.io/w-state-bond-dimension/) · [Version 1.0](https://github.com/GhoulRabbit/w-state-bond-dimension/tree/v1.0) · [Citation](CITATION.cff)

How large must the matrices be in an exact translation-invariant periodic matrix product representation of the W state? The sharp length bound allows arbitrary complex matrices and an arbitrary all-zero amplitude. For D ≥ 3 it is attained by zero-one matrices. At every sufficiently large n the upper bound is √n + n^(1/4+o(1)). Both d(8) and d(9) equal four. The paper also proves square-root growth for Dicke states of each fixed positive weight.

W 态的平移不变周期 MPS 最小键维如何增长？固定复矩阵大小 D ≥ 2，至多精确表示 D(D−1)+1 个站点，且能达到。对所有长度确定渐近式 d(n) ∼ √n，订正八站与九站的表值。

Zirun Nie. The translation-invariant bond dimension of the W state. Preprint, version 1.0, 26 December 2026. https://github.com/GhoulRabbit/w-state-bond-dimension/tree/v1.0
