import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

namespace Secant
set_option maxHeartbeats 800000

/-- The inverse second derivative on the modes of order at least two. -/
def weight (m : ℕ) : ℝ := if 2 ≤ m then 1/(m:ℝ)^2 else 0

private def tail (m : ℕ) : ℝ :=
  if m ≤ 2 then 1/16 + 1/81 + 1/256 + 1/192
  else if m = 3 then 1/81 + 1/256 + 1/192
  else if m = 4 then 1/256 + 1/192
  else 1 / (3 * ((m:ℝ) - 1)^3)

lemma weight_bounds (m : ℕ) : 0 ≤ weight m ∧ weight m ≤ 1/4 := by
  unfold weight
  split_ifs with h
  · have r : 2 ≤ (m:ℝ) := by exact_mod_cast h
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
      (by nlinarith : (4:ℝ) ≤ (m:ℝ)^2)⟩
  · norm_num

private theorem step (m : ℕ) : weight m ^ 2 ≤ tail m - tail (m+1) := by
  by_cases h : m < 5
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [tail,weight]
  have hr : (5:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_lt h
  have u : 0 < (m:ℝ) - 1 := by linarith
  simp only [tail,weight,if_pos (show 2 ≤ m by omega),if_neg (show ¬ m ≤ 2 by omega),
    if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 4 by omega),
    if_neg (show ¬ m+1 ≤ 2 by omega), if_neg (show m+1 ≠ 3 by omega),
    if_neg (show m+1 ≠ 4 by omega), Nat.cast_add,Nat.cast_one, add_sub_cancel_right]
  have hm : (0:ℝ) < m := by linarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (m:ℝ)^3 * (18 * (m:ℝ)^2 - 24 * (m:ℝ) + 9) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg ((m:ℝ)-2)])
  linarith only [hp]

private lemma tail_bound (s : Finset ℕ) : ∑ i ∈ s, weight i ^ 2 ≤ (25:ℝ)/288 := by
  let n := s.sup id + 1
  have sub : s ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have ht : 0 ≤ tail n := by
    unfold tail
    split_ifs with h h' h'' <;> try norm_num
    have : (2:ℝ) < n := by exact_mod_cast Nat.lt_of_not_le h
    have : 0 < (n:ℝ)-1 := by linarith
    positivity
  calc
    _ ≤ ∑ i ∈ Finset.range n, weight i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ i ∈ Finset.range n, (tail i - tail (i+1)) :=
      Finset.sum_le_sum (fun i _ => step i)
    _ = tail 0 - tail n := by
      have h := Finset.sum_range_sub (fun k => -tail k) n
      simp only [neg_sub_neg] at h
      exact h
    _ ≤ _ := by
      have : tail 0 ≤ (25:ℝ)/288 := by norm_num [tail]
      linarith

theorem kernel_bound (s : Finset ℤ) :
    ∑ i ∈ s, (weight i.natAbs)^2 ≤ (5/12:ℝ)^2 := by
  have ha (t : Finset ℤ) (h : Set.InjOn Int.natAbs (↑t : Set ℤ)) :
      ∑ i ∈ t, weight i.natAbs ^ 2 ≤ (25:ℝ)/288 := by
    have b := tail_bound (t.image Int.natAbs)
    rw [Finset.sum_image h] at b
    exact b
  have p := ha (s.filter (fun i => 0 ≤ i)) (by
    intro i hi j hj e
    have u := (Finset.mem_filter.mp hi).2
    have v := (Finset.mem_filter.mp hj).2
    omega)
  have q := ha (s.filter (fun i => ¬ 0 ≤ i)) (by
    intro i hi j hj e
    have u := (Finset.mem_filter.mp hi).2
    have v := (Finset.mem_filter.mp hj).2
    omega)
  have e := Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ i)
    (fun i : ℤ => weight i.natAbs ^ 2)
  linarith
end Secant
