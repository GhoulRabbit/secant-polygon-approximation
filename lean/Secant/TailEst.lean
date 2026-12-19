import Secant.Kernel
import Secant.CircleNorm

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


/-- An inverse on precisely the high frequencies. -/
def HighInverse (g h : C₀) : Prop :=
  ∀ n : ℤ, fourierCoeff g n = (weight n.natAbs : ℂ) * fourierCoeff h n

lemma high_abs {g h : C₀} (hg : HighInverse g h) (n : ℤ) :
    ‖fourierCoeff g n‖ = weight n.natAbs * ‖fourierCoeff h n‖ := by
  rw [hg n,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_bounds _).1]

theorem high_rms {g h : C₀} (hg : HighInverse g h) :
    rms g ≤ 1/4 * rms h := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (rms_nn _))
  rw [mul_pow]
  refine hasSum_le (fun n => ?_) (parseval g) ((parseval h).mul_left ((1/4:ℝ)^2))
  dsimp
  rw [high_abs hg, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (weight_bounds _).1 (weight_bounds _).2 2) (sq_nonneg _)

lemma high_partial {g h : C₀} (hg : HighInverse g h) (s : Finset ℤ) :
    ∑ n ∈ s, ‖fourierCoeff g n‖ ≤ 5/12 * rms h := by
  have sq : ∑ n ∈ s, ‖fourierCoeff h n‖ ^ 2 ≤ rms h ^ 2 := by
    rw [← (parseval h).tsum_eq]
    exact (parseval h).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  simp_rw [high_abs hg]
  exact (Real.sum_mul_le_sqrt_mul_sqrt s (fun n => weight n.natAbs)
    (fun n => ‖fourierCoeff h n‖)).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num, kernel_bound s⟩)
        (Real.sqrt_le_iff.mpr ⟨rms_nn h,sq⟩) (Real.sqrt_nonneg _) (by norm_num))

theorem high_pointwise {g h : C₀} (hg : HighInverse g h) (x : X) :
    ‖g x‖ ≤ 5/12 * rms h := by
  have hs : Summable (fun n => ‖fourierCoeff g n‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (high_partial hg)
  have hx := has_pointwise_sum_fourier_series_of_summable (summable_norm_iff.mp hs) x
  refine le_trans (hx.norm_le_of_bounded hs.hasSum ?_) (hs.tsum_le_of_sum_le (high_partial hg))
  intro i
  simp only [norm_smul, wave_norm, mul_one, le_refl]

/-- Only the high Fourier equations are needed in this estimate. -/
theorem high_control {V W g : C₀}
    (hv : rms V ≤ 9/8) (hg : HighInverse g (W * fourier 1 + V * g)) :
    rms g ≤ 8/17 * rms W := by
  let h : C₀ := W * fourier 1 + V * g
  have hsum : rms h ≤ rms W + 15/32 * rms h := by
    have hb : 0 ≤ 5/12 * rms h := mul_nonneg (by norm_num) (rms_nn _)
    have e : rms (V*g) ≤ rms V * (5/12 * rms h) :=
      rms_mul V g hb (high_pointwise hg)
    refine (rms_add _ _).trans ?_
    rw [rms_wave]
    exact add_le_add le_rfl (e.trans ((mul_le_mul_of_nonneg_right hv hb).trans (by
      change (9:ℝ)/8 * (5/12 * rms h) ≤ 15/32 * rms h
      exact le_of_eq (by ring))))
  have hb : rms g ≤ 1/4 * rms h := high_rms hg
  linarith only [hsum,hb]
end
end Secant
