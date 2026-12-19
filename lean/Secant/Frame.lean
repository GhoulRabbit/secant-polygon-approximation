import Secant.Rigidity

open MeasureTheory AddCircle
open scoped Real
noncomputable section
namespace Secant
set_option maxHeartbeats 310000

local notation "τ" => (2 * Real.pi)
local notation "S" => AddCircle τ
local notation "C₀" => C(S, ℂ)
local instance positivePeriod : Fact (0 < τ) := ⟨by positivity⟩

/-- Differentiation on the real periodic lift, with period 2π. -/
def D (f v : C₀) : Prop := ∀ t : ℝ, HasDerivAt (fun r : ℝ => f (r : S)) (v (t : S)) t

lemma fc_interval (f : C₀) (n : ℤ) :
    fourierCoeffOn positivePeriod.out (fun t : ℝ => f (t : S)) n = fourierCoeff f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0,sub_zero,zero_add]

lemma D.coefficient {f v : C₀} (dv : D f v) (n : ℤ) :
    fourierCoeff v n = Complex.I * n * fourierCoeff f n := by
  let F := fun t : ℝ => f (t : S)
  let G := fun t : ℝ => v (t : S)
  have d : ∀ x ∈ Set.uIcc (0:ℝ) τ, HasDerivAt F (G x) x := fun x _ => dv x
  have cg : Continuous G := v.continuous.comp (AddCircle.continuous_mk' τ)
  have ig : IntervalIntegrable G volume 0 τ := cg.intervalIntegrable _ _
  have e : F τ - F 0 = 0 :=
    sub_eq_zero.mpr (congrArg f ((AddCircle.coe_period τ).trans (AddCircle.coe_zero τ).symm))
  by_cases hn : n = 0
  · subst n
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d ig
    rw [e] at h
    rw [fourierCoeff_eq_intervalIntegral v 0 0,zero_add]
    simp only [neg_zero,fourier_zero,one_smul,Int.cast_zero,mul_zero,zero_mul]
    change (1 / τ) • (∫ t in (0:ℝ)..τ, G t) = 0
    rw [h,smul_zero]
  have h := fourierCoeffOn_of_hasDerivAt positivePeriod.out hn d ig
  rw [e,mul_zero,zero_sub,Complex.ofReal_zero,sub_zero] at h
  unfold F G at h
  rw [fc_interval,fc_interval] at h
  push_cast at h
  have p : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have c : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have i := Complex.I_ne_zero
  rw [h]
  field_simp
  ring

/-- Coordinates of a closed frame, with the determinant fixed just at the origin. -/
structure Frame (V : C₀) where
  x : C₀
  y : C₀
  u : C₀
  v : C₀
  a : C₀
  b : C₀
  dx : D x u
  dy : D y v
  du : D u a
  dv : D v b
  da : D a (-(V*u))
  db : D b (-(V*v))
  det : u 0 * b 0 - v 0 * a 0 = 1

lemma closed_solution {V x u a : C₀} (dx : D x u) (du : D u a) (da : D a (-(V*u))) :
    Solves V u := by
  refine ⟨by rw [dx.coefficient]; simp,fun n => ?_⟩
  have h := da.coefficient n
  rw [du.coefficient] at h
  have hneg : -(V*u) = (-1:ℂ) • (V*u) := by simp
  rw [hneg,fc_smul,neg_one_mul] at h
  apply neg_injective
  rw [h]
  linear_combination (n:ℂ)^2 * fourierCoeff u n * Complex.I_sq

theorem Frame.two {V : C₀} (p : Frame V) : TwoSolutions V := by
  refine ⟨p.u,p.v,closed_solution p.dx p.du p.da,closed_solution p.dy p.dv p.db,?_⟩
  intro r s e
  have zm (t : S) : r * p.u t + s * p.v t = 0 := by
    simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
        ContinuousMap.zero_apply] using DFunLike.congr_fun e t
  have h := ((p.du 0).const_mul r).add ((p.dv 0).const_mul s)
  have h0 : HasDerivAt (fun z : ℝ => r * p.u (z : S) + s * p.v (z : S)) 0 0 := by
    simp_rw [zm]
    exact hasDerivAt_const 0 0
  have h1 : r * p.a 0 + s * p.b 0 = 0 := by
    simpa only [coe_zero] using h.unique h0
  constructor
  · linear_combination p.b 0 * zm 0 - p.v 0 * h1 - r * p.det
  · linear_combination p.u 0 * h1 - p.a 0 * zm 0 - s * p.det

theorem Frame.stable {V : C₀} (p : Frame V) :
    (∫ t, ‖V t - 1‖^2 ∂haarAddCircle) ≤
      17 * ((∫ t, ‖V t‖^2 ∂haarAddCircle) - 1) := by
  simpa only [rms_sq,ContinuousMap.sub_apply,fourier_zero] using stability V p.two

theorem Frame.rigid {V : C₀} (p : Frame V)
    (h : (∫ t, ‖V t‖^2 ∂haarAddCircle) ≤ 1) : ∀ t, V t = 1 :=
  energy_rigid V p.two (by rwa [rms_sq])

end Secant
