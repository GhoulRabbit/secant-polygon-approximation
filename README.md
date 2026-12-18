# A secant map for best polygonal approximation

Zirun Nie · Qiuzhen College, Tsinghua University · 10 December 2026 · Version 1.0

[Read the paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/secant-polygon-approximation/) · [TeX source](paper.tex)

## Is the best symmetric-difference approximation of an oval by polygons related to a billiard dynamical system?

For every smooth positively curved oval and every n ≥ 3, the minimum weighted missing-plus-excess area over free convex n-gons is exactly a minimum of the symplectic action over convex n-periodic orbits of an explicit area-preserving map on a bounded annulus.

With equal weights, each side of a stationary polygon crosses the oval at its quarter points. The appropriate secant has a globally unique forward continuation. The tangent lines at its two crossings are the two eigendirections of the derivative, with constant reciprocal eigenvalues.

The annulus and its primitive are explicit for all positive penalty weights. For ellipses the minimizing polygons are affine images of regular polygons of a computed radius. Every minimum error has an elementary closed formula.

At the disk, two-sided differentiability of the minimum error for every number of sides forces the normal velocity of the deformation to be infinitesimally affine. For each n ≥ 3 the jump of the one-sided derivatives controls the nth Fourier coefficient, with a lower multiplier uniform in n.

## 用多边形逼近卵形曲线的最小对称差面积，对应哪一种台球动力系统？

Serge Tabachnikov 在海德堡工作坊问，允许多边形自由穿过卵形曲线时，最小对称差面积和哪个台球系统有关。对称差就是两块图形只有一块覆盖的面积。我们构造了具体的保面积映射。最优多边形每条边的四分之一点和四分之三点都在曲线上；沿顶点走一圈得到周期轨道，把每步作用量加起来便能恢复最小误差。对圆作微小变形时，如果所有边数的最小误差都有双侧导数，变形的一阶部分只能来自仿射变换。

## Earlier results and problem sources

Serge Tabachnikov posed the area problem in the Heidelberg open-problem list, arXiv:2602.12896, subsection on approximating an oval by polygons in symmetric difference. Albers and Tabachnikov had asked the related action question in Pacific Journal of Mathematics (2024), p. 22. Classical Dowker-type inequalities and weighted free approximation precede this paper. Here the free polygon itself becomes a periodic orbit, with the exact global action identity and first-variation rigidity. [Tabachnikov's Heidelberg problem](https://arxiv.org/abs/2602.12896) · [Albers and Tabachnikov, earlier question on page 22](https://doi.org/10.2140/pjm.2024.330.1) · [Eggleston, Dowker-type theorems](https://doi.org/10.1112/plms/s3-7.1.351).

## Verification

The Python companion evaluates the map and its differential over rational points of a nonelliptic oval, checks the action against independent exact polygon clipping, and verifies the disk formulas and Fourier response numerically. Independent peer review and Lean formalization are pending. [Verification code](verify.py) · [Recorded output](verification.txt).

PDF SHA-256 `9275b983ec4c09ac9b86b364bdc01bf803ad9448c1a69a7787068bdb3f266f7a`.

## Citation

Zirun Nie. A secant map for best polygonal approximation. Preprint, version 1.0, 10 December 2026. https://ghoulrabbit.github.io/secant-polygon-approximation/
