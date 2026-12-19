import Secant.TailEst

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


/-- The Fourier form of -f'' = V f on a circle scaled to period 2π.
We impose the mean-zero condition on f as well as the equation. -/
def Solves (V f : C₀) : Prop :=
  fourierCoeff f 0 = 0 ∧
    ∀ n : ℤ, fourierCoeff (V*f) n = (n:ℂ)^2 * fourierCoeff f n

def TwoSolutions (V : C₀) : Prop :=
  ∃ f g : C₀, Solves V f ∧ Solves V g ∧
    ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0

lemma rms_zero {f : C₀} (h : rms f = 0) : f = 0 := by
  have e : lift₂ f = 0 := norm_eq_zero.mp h
  apply (ContinuousMap.toLp_inj (p := 2) (𝕜 := ℂ) μ).mp
  rw [map_zero]
  exact e

lemma Solves.smul {V f : C₀} (hf : Solves V f) (c : ℂ) : Solves V (c • f) := by
  refine ⟨by rw [fc_smul,hf.1,mul_zero],fun n => ?_⟩
  rw [mul_smul_comm,fc_smul,fc_smul,hf.2]
  ring

lemma Solves.add {V f g : C₀} (hf : Solves V f) (hg : Solves V g) : Solves V (f+g) := by
  refine ⟨by rw [fc_add,hf.1,hg.1,add_zero],fun n => ?_⟩
  rw [mul_add,fc_add,fc_add,hf.2,hg.2,mul_add]

lemma kill_minus {V : C₀} (hs : TwoSolutions V) :
    ∃ f : C₀, Solves V f ∧ fourierCoeff f (-1) = 0 ∧ f ≠ 0 := by
  obtain ⟨f,g,hf,hg,li⟩ := hs
  by_cases h : fourierCoeff f (-1) = 0
  · refine ⟨f,hf,h,fun e => one_ne_zero (li 1 0 ?_).1⟩
    simp [e]
  let a := fourierCoeff g (-1)
  let b := -fourierCoeff f (-1)
  refine ⟨a • f + b • g, (hf.smul a).add (hg.smul b), ?_, fun e => ?_⟩
  · rw [fc_add,fc_smul,fc_smul]
    unfold a b
    ring
  · exact (neg_ne_zero.mpr h) (li a b e).2

lemma decompose {V f : C₀} (hf : Solves V f) (hm : fourierCoeff f (-1) = 0)
    (a c : ℂ) (ha : fourierCoeff f 1 = a) :
    HighInverse (f - a • fourier 1) (V*f - c • fourier 1) := by
  intro n
  rw [fc_sub,fc_sub,fc_smul,fc_smul,fc_wave,hf.2]
  by_cases hn : 2 ≤ n.natAbs
  · rw [if_neg (show n ≠ 1 by omega),mul_zero,mul_zero,sub_zero,sub_zero,
      weight, if_pos hn]
    have e : ((n.natAbs:ℕ):ℂ)^2 = (n:ℂ)^2 := by
      rcases le_total 0 n with t|t
      · have z : ((n.natAbs:ℕ):ℂ) = (n:ℂ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg t]
        rw [z]
      · have z : ((n.natAbs:ℕ):ℂ) = -(n:ℂ) := by
          rw [← Int.cast_natCast,show (n.natAbs:ℤ) = -n by omega, Int.cast_neg]
        rw [z,neg_sq]
    have en : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    rw [e]
    field_simp
  · have : n = 0 ∨ n = 1 ∨ n = -1 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [weight,hf.1,ha,hm]

theorem first_wave {V : C₀} (hs : TwoSolutions V) (hv : rms V ≤ 9/8) :
    ∃ f : C₀, Solves V f ∧ fourierCoeff f (-1) = 0 ∧ fourierCoeff f 1 = 1 := by
  obtain ⟨f,hf,hm,ne⟩ := kill_minus hs
  have e : fourierCoeff f 1 ≠ 0 := by
    intro h
    have h0 : HighInverse f ((0:C₀) * fourier 1 + V*f) := by
      simpa using decompose hf hm 0 0 h
    have b := high_control hv h0
    have hzero : rms (0:C₀) = 0 := by simp [rms]
    rw [hzero,mul_zero] at b
    exact ne (rms_zero (le_antisymm b (rms_nn _)))
  refine ⟨_,hf.smul (fourierCoeff f 1)⁻¹,?_,?_⟩
  · rw [fc_smul,hm,mul_zero]
  · rw [fc_smul,inv_mul_cancel₀ e]

lemma resonant_gap {V : C₀} (hs : TwoSolutions V) (hv : rms V ≤ 9/8) :
    ‖(1:ℂ) - fourierCoeff V 0‖ ≤ 8/17 * rms (V - fourierCoeff V 0 • fourier 0)^2 := by
  obtain ⟨f,hf,hm,hp⟩ := first_wave hs hv
  let a := fourierCoeff V 0
  let W := V - a • fourier 0
  let g := f - fourier 1
  have hd : HighInverse g (W * fourier 1 + V * g) := by
    have E : W * fourier 1 + V * g = V * f - a • fourier 1 := by
      ext t
      simp only [W,g,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
        ContinuousMap.smul_apply,smul_eq_mul,fourier_zero]
      ring
    rw [E]
    simpa only [one_smul] using decompose hf hm 1 a hp
  have e : fourierCoeff g 1 = 0 := by
    unfold g
    rw [fc_sub (T := T) f (fourier 1) 1,hp,fc_wave (T := T) 1 1,if_pos rfl,sub_self]
  have E : fourierCoeff (T := T) (V * fourier (T := T) 1) 1 = a := by
    rw [fc_inner,ContinuousMap.inner_toLp]
    unfold a
    rw [fourierCoeff]
    congr 1
    funext t
    rw [ContinuousMap.mul_apply,mul_assoc,← fourier_neg,← fourier_add,
      add_neg_cancel,neg_zero,fourier_zero,mul_one,one_smul]
  have G : fourierCoeff (W*g) 1 = 1 - a := by
    have eq : W*g = V*f - V*fourier 1 - a • g := by
      ext t
      simp only [W,g,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
        smul_eq_mul,fourier_zero]
      ring
    rw [eq,fc_sub,fc_sub,fc_smul,e,mul_zero,sub_zero,E,hf.2,hp]
    norm_num
  change ‖(1:ℂ)-a‖ ≤ 8/17 * rms W ^ 2
  rw [← G]
  refine (fc_product_bound W g 1).trans ?_
  exact (mul_le_mul_of_nonneg_left (high_control hv hd) (rms_nn W)).trans (le_of_eq (by ring))
end
end Secant
