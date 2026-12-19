# Periodic frames, curvature and the penalty crossing

The Lean project is a partial formalization of Sections 8–9 of [the paper](../paper.pdf#page=17). It uses Lean 4.19.0 and the mathlib revision pinned in [lakefile.toml](lakefile.toml). Run the commands below from the `lean` directory with Python 3.10 or later. The two Lake setup commands require access to the pinned dependencies.

```sh
lake update
lake exe cache get
lake env python verify.py
```

[verify.py](verify.py) copies the source into a fresh directory, compiles the modules with warnings treated as errors, imports the resulting library and runs `#print axioms` on each named theorem and lemma. The report includes the SHA-256 digests of the source files. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. [Recorded build and dependency audit](verification.txt).

## Mathematical inputs

A frame on the circle of period 2π consists of two periodic coordinates x, y and their first two derivatives u, v, a, b. The derivative of (a,b) equals −V(u,v). At the origin ub − va = 1. The formalism allows complex-valued components, so squared norms use absolute values. Integration uses probability Haar measure. The paper supplies a real frame by reparametrizing a closed oval and rescaling its affine length.

* [Kernel](Secant/Kernel.lean), [CircleNorm](Secant/CircleNorm.lean) and [TailEst](Secant/TailEst.lean) establish the Fourier estimates, including the uniform 5/12 bound on the high modes.
* [Hill](Secant/Hill.lean) imposes the coefficient equations for two independent mean-zero solutions and isolates the first mode. [Rigidity](Secant/Rigidity.lean) proves `Secant.stability` and the equality case. For a genuine periodic frame, [Frame](Secant/Frame.lean) derives the coefficient equations from derivatives of periodic lifts, derives independence, and proves `Secant.Frame.stable` and `Secant.Frame.rigid`.
* [Coefficients](Secant/Coefficients.lean) uses the lower-case coefficients cᵢ = (1−q) Cᵢ in the paper. `Secant.bound_from_moments` verifies the sixth-order gap including q = 2/3. `Secant.Frame.detect` deduces V = 1 under the explicit fourth-order equality and sixth-order comparison.
* [Threshold](Secant/Threshold.lean) takes phase functions, an attained maximum, continuity, signs outside a window and a common slope bound inside. `Secant.crossing` proves uniqueness and existence of the zero even if the maximizing phase changes. `Secant.pivot` checks the coefficient at q = 2/3. `Secant.displacement_floor` proves the lower bound 1/672 from the stated moment inequalities. `Secant.root_control` converts the uniform remainder and variation bounds into an explicit location error for a zero. Here e = (2π/n)² and the gap is multiplied by ρ²/(Lh⁴).

## Scope

The construction of the polygon map and collar, the uniform mesh estimates, the contraction, the smooth expansion and its derivative estimates, the first-moment comparison for a convex curve and the final integration recovering an ellipse are analytic and geometric arguments in the paper. Lean does not compute a polygonal optimizer or certify those steps. The two nonelliptic numerical tests in the parent directory are separate checks.
