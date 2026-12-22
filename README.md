# A secant map for best polygonal approximation

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 19 December 2026

[Read the paper](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/secant-polygon-approximation/) · [TeX source](paper.tex) · [Lean proof guide](lean/README.md) · [Cite this version](CITATION.cff)

## Polygonal approximation of ovals

Does an ellipse cost more to approximate than another oval?

Fix two smooth, strictly positively curved ovals of equal affine length, exactly one of them an ellipse. Approximate each by a free convex n-gon. Charge α per unit area missed and β per unit area in excess. Let q = (β/(α+β))².

For every sufficiently large n there is exactly one threshold qₙ between zero and one. The ellipse has the larger minimum error for q below qₙ and the smaller one above it. The thresholds eventually decrease to 2/3 from above. Their leading displacement is ((b−1)/(84(1−a))) (2π/n)², with remainder O(n⁻⁴). Here a and b are the first and second moments of affine curvature after normalizing the affine length to 2π. [Theorem 5.2](paper.pdf#page=8) · [Proof of uniqueness](paper.pdf#page=18).

Every stationary convex n-gon has the same all-orders expansion, uniformly over 0 < q < 1 after normalization by β(1−q). For analytic ovals the variation in normalized cost is exponentially small. For any fixed penalties, agreement with an ellipse up to o(n⁻⁶) on an unbounded subsequence forces an area-preserving affine equivalence. For q ≠ 2/3, o(n⁻⁴) suffices.

## Billiards for symmetric-difference approximation

Which billiard system describes the least symmetric-difference area?

[Tabachnikov’s Heidelberg question](https://arxiv.org/abs/2602.12896) asks for the dynamics behind free polygonal approximation. See also [Albers and Tabachnikov, page 22](https://doi.org/10.2140/pjm.2024.330.1). The secant map extends each chord about its midpoint by the factor (α+β)/β. For equal weights the two crossings sit at the quarter points of the side. The convex periodic orbits are exactly the stationary polygons. [Theorem 1.1](paper.pdf#page=2) gives the minimum action formula for every n ≥ 3.

The new results in version 2 begin in [Section 5](paper.pdf#page=8). The weighted free problem complements the [inscribed and circumscribed higher-order formulas](https://arxiv.org/abs/2311.01121). A [rescaled chord](paper.pdf#page=10) gives uniform estimates through coalescing crossings. A [single periodic phase](paper.pdf#page=12) accounts for all convex stationary polygons. At q = 2/3 the whole fourth-order term vanishes, and [a Hill equation bound](paper.pdf#page=17) recovers strictness from the second moment.

## 多边形逼近的最小对称差与台球动力系统

用多边形逼近卵形曲线的最小对称差面积，对应哪一种台球动力系统？

海德堡问题允许多边形的边穿过曲线。漏掉和多出的面积同价时，最优多边形每条边的两个四等分点都在曲线上。把两点间的弦向两端等量延长，逐边延续，就得到一个保面积的割线映射。沿着凸周期轨道累加作用量，便可求出最小误差。

第二版追问，仿射周长相同的椭圆和非椭圆，谁更难逼近？边数足够多时，随着漏算相对代价降低，两者的最小误差恰好相等一次。临界参数 qₙ 从上方趋近 2/3。在极限权重处，所有光滑卵形曲线的四阶项同时消失，六阶项仍可识别椭圆。

## Reproducibility and scope

The [Lean sources and scope](lean/README.md) and [audit](lean/verification.txt) cover 48 named results in eight proof modules. These include the periodic-frame estimate, coefficient comparison, and a conditional maximum and root-location argument. Geometry and uniform asymptotics are proved in the paper. The preprint has no claim of full formalization or independent peer review.

Run the following standalone checks with Python 3.10 or later from this directory. They use the standard library.

[python verify.py](verify.py) checks the secant map, polygon clipping, disk optima and Fourier response. [Output](verification.txt).

[python asymptotics.py](asymptotics.py) solves the crossing equations at four weight ratios on two nonelliptic ovals. [Forty coefficient checks](asymptotics.txt).

[python crossing.py](crossing.py) tests the predicted shift along symmetric stationary branches. [Eight numerical crossings](crossing.txt). These tests do not assume the selected branch is a global optimizer.

Astra, an AI assistant from OpenAI, developed the constructions and proofs, prepared the manuscript and wrote the tests and Lean files.

## Citation

Zirun Nie. A secant map for best polygonal approximation. Preprint, version 2.0, 19 December 2026. [Fixed version](https://github.com/GhoulRabbit/secant-polygon-approximation/tree/v2.0) · [Original version of 10 December 2026](https://github.com/GhoulRabbit/secant-polygon-approximation/tree/v1.0).

PDF SHA-256 `52bfe17fa25ece81c9368a637bff2c4680a9dbb039a062869d801783c39a6520`.
