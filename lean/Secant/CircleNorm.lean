import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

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


/-- Root mean square with normalized Haar measure. -/
def rms (f : C₀) : ℝ := ‖lift₂ f‖

lemma rms_nn (f : C₀) : 0 ≤ rms f := norm_nonneg _

lemma rms_sq (f : C₀) : rms f ^ 2 = ∫ x, ‖f x‖^2 ∂μ := by
  unfold rms
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousMap.inner_toLp]
  rw [← integral_re]
  · congr 1
    funext x
    simpa only [RCLike.inner_apply',mul_comm] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm
  · exact (f.continuous.mul f.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma parseval (f : C₀) :
    HasSum (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) (rms f ^ 2) := by
  let a := fourierBasis.repr (lift₂ f)
  have H : Summable (fun n : ℤ => ‖a n‖ ^ (2:ℕ)) := by
    simpa using Memℓp.summable (p := 2) (by norm_num) a.property
  have E : ‖a‖ ^ 2 = ∑' n : ℤ, ‖a n‖ ^ 2 := by
    apply_mod_cast lp.norm_rpow_eq_tsum (by norm_num) a
  have H' := H.hasSum
  rw [← E] at H'
  simpa only [a, fourierBasis_repr, fourierCoeff_toLp, LinearIsometryEquiv.norm_map, rms]
    using H'

lemma rms_add (f g : C₀) : rms (f+g) ≤ rms f + rms g := by
  unfold rms
  rw [map_add]
  exact norm_add_le _ _

lemma rms_mul (f g : C₀) {b : ℝ} (hb : 0 ≤ b) (hg : ∀ t, ‖g t‖ ≤ b) :
    rms (f*g) ≤ rms f * b := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nn f) hb)
  rw [mul_pow,rms_sq,rms_sq,← integral_mul_const]
  apply integral_mono
  · exact (by fun_prop : Continuous fun t => ‖(f*g) t‖^2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (by fun_prop : Continuous fun t => ‖f t‖^2 * b^2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro t
    simp only [ContinuousMap.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg t) 2) (sq_nonneg _)

omit [Fact (0 < T)] in
lemma wave_norm (n : ℤ) (t : X) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

lemma rms_wave (f : C₀) (n : ℤ) : rms (f * fourier n) = rms f := by
  apply (sq_eq_sq₀ (rms_nn _) (rms_nn _)).mp
  simp only [rms_sq,ContinuousMap.mul_apply,norm_mul,wave_norm,mul_one]

lemma fc_inner (f : C₀) (n : ℤ) :
    fourierCoeff f n = ⟪lift₂ (fourier n),lift₂ f⟫_ℂ := by
  rw [ContinuousMap.inner_toLp, fourierCoeff]
  simp only [smul_eq_mul, fourier_neg, mul_comm]

lemma fc_wave (n m : ℤ) :
    fourierCoeff (T := T) (fourier m) n = if n = m then 1 else 0 := by
  rw [fc_inner]
  exact (orthonormal_iff_ite.mp (orthonormal_fourier (T := T))) n m

lemma fc_sub (f g : C₀) (n : ℤ) :
    fourierCoeff (f-g) n = fourierCoeff f n - fourierCoeff g n := by
  rw [fc_inner,fc_inner,fc_inner,map_sub,inner_sub_right]

lemma fc_add (f g : C₀) (n : ℤ) :
    fourierCoeff (f+g) n = fourierCoeff f n + fourierCoeff g n := by
  rw [fc_inner,fc_inner,fc_inner,map_add,inner_add_right]

lemma fc_smul (f : C₀) (c : ℂ) (n : ℤ) :
    fourierCoeff (c • f) n = c * fourierCoeff f n := by
  rw [fc_inner,fc_inner,map_smul,inner_smul_right]

lemma rms_difference (f : C₀) (c : ℂ) :
    rms (f - c • fourier 0) ^ 2 = rms f ^ 2 + ‖c‖^2 -
      2 * (fourierCoeff f 0 * conj c).re := by
  have e : rms (fourier (T := T) 0) ^ 2 = 1 := by simp [rms_sq,wave_norm]
  unfold rms at *
  rw [map_sub,map_smul,norm_sub_sq (𝕜 := ℂ), norm_smul,mul_pow,e,mul_one,
    inner_smul_right, fc_inner]
  rw [← inner_conj_symm (lift₂ f) (lift₂ (fourier 0))]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.conj_conj, RCLike.re_to_complex]
  ring

lemma fc_product_bound (f g : C₀) (n : ℤ) :
    ‖fourierCoeff (f*g) n‖ ≤ rms f * rms g := by
  let d : C₀ := ⟨fun t => fourier n t * conj (f t), (fourier n).continuous.mul f.continuous.star⟩
  have h : fourierCoeff (f*g) n = ⟪lift₂ d,lift₂ g⟫_ℂ := by
    rw [fourierCoeff,ContinuousMap.inner_toLp]
    congr 1
    funext t
    simp only [smul_eq_mul, fourier_neg, d,ContinuousMap.coe_mk,
        ContinuousMap.mul_apply,map_mul, starRingEnd_apply,star_star]
    ring
  have e : rms d = rms f := by
    apply (sq_eq_sq₀ (rms_nn _) (rms_nn _)).mp
    simp only [rms_sq,d,ContinuousMap.coe_mk,norm_mul,wave_norm,RCLike.norm_conj,one_mul]
  rw [h,← e]
  exact norm_inner_le_norm _ _
end
end Secant
