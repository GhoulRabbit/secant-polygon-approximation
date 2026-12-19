import Secant.Hill

namespace Secant

open MeasureTheory AddCircle
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {T : ℝ} [Fact (0 < T)]
local notation "X" => AddCircle T
local notation "C₀" => C(X, ℂ)
local notation "μ" => (haarAddCircle (T := T))
local notation "lift₂" => (ContinuousMap.toLp (E := ℂ) 2 μ ℂ)


/-- A quantitative rigidity bound for the Hill potential. -/
theorem stability (V : C₀) (hs : TwoSolutions V) :
    rms (V - fourier 0)^2 ≤ 17 * (rms V ^ 2 - 1) := by
  by_cases hv : rms V ≤ 9/8
  · let a := fourierCoeff V 0
    have va : rms (V - a • fourier 0)^2 = rms V ^ 2 - ‖a‖ ^ 2 := by
      rw [rms_difference]
      change _ + _ - 2 * (a * conj a).re = _
      rw [Complex.mul_conj,Complex.ofReal_re,← Complex.sq_norm]
      ring
    have v1 : rms (V - fourier 0)^2 = rms V ^ 2 + 1 - 2 * a.re := by
      simpa only [one_smul,norm_one,one_pow,map_one,mul_one] using rms_difference V 1
    have r : 1 - a.re ≤ 8/17 * (rms V ^ 2 - ‖a‖ ^ 2) := by
      rw [← va]
      have hr : 1 - a.re ≤ ‖(1:ℂ)-a‖ := by
        simpa only [Complex.sub_re,Complex.one_re] using (Complex.re_le_norm (1-a))
      exact hr.trans (resonant_gap hs hv)
    have p : 0 ≤ 1 + ‖a‖^2 - 2*a.re := by
      nlinarith only [Complex.re_le_norm a,sq_nonneg (1-‖a‖)]
    linarith only [v1,r,p]
  · have e : rms (V - fourier 0) ≤ rms V + 1 := by
      have w : rms (fourier (T:=T) 0) = 1 := by
        have hs' : rms (fourier (T:=T) 0)^2 = 1 := by simp [rms_sq,wave_norm]
        nlinarith [rms_nn (fourier (T:=T) 0)]
      unfold rms at *
      rw [map_sub,← w]
      exact norm_sub_le _ _
    have ha : 9/8 < rms V := lt_of_not_ge hv
    have r := pow_le_pow_left₀ (rms_nn _) e 2
    nlinarith only [r,mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ rms V + 1 by linarith)]

theorem energy_min (V : C₀) (hs : TwoSolutions V) : 1 ≤ rms V ^ 2 := by
  linarith only [stability V hs,sq_nonneg (rms (V - fourier 0))]

theorem energy_rigid (V : C₀) (hs : TwoSolutions V) (le : rms V ^ 2 ≤ 1) :
    ∀ t, V t = 1 := by
  have r : rms (V - fourier 0) = 0 := by
    nlinarith only [stability V hs,le]
  have a := sub_eq_zero.mp (rms_zero r)
  intro t
  rw [a,fourier_zero]
end
end Secant
