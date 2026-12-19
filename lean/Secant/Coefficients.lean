import Secant.Frame

open MeasureTheory AddCircle
noncomputable section
namespace Secant
set_option maxHeartbeats 700000

/-- Coefficients divided by the outside penalty. -/
def c3 (q : ℝ) := (1-q)/24
def c5 (q : ℝ) := (1-q)*(2-3*q)/480
def c7 (q : ℝ) := (1-q)*(17-60*q+45*q^2)/40320
def gap (q : ℝ) := 9*(1-q)*(3-4*q+3*q^2)/201600
def rate (q : ℝ) := if q = 2/3 then (1:ℝ)/685440 else gap q
def coeff (q a b : ℝ) := c7 q * b - 4 * c5 q ^ 2 / (3 * c3 q) * (b-a^2)

theorem square_correction (q : ℝ) (h : q < 1) :
    c7 q - 4 * c5 q ^ 2 / (3*c3 q) = - gap q := by
  unfold c7 c5 c3 gap
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  field_simp
  ring

theorem rate_pos (q : ℝ) (h : q < 1) : 0 < rate q := by
  unfold rate
  split
  · norm_num
  · unfold gap
    have : 0 < 3-4*q+3*q^2 := by nlinarith [sq_nonneg (3*q-2)]
    have : 0 < 1-q := sub_pos.mpr h
    positivity

theorem bound_from_moments {a b q : ℝ} (h : q < 1)
    (h4 : c5 q * a = c5 q) (he : b+1-2*a ≤ 17*(b-1)) :
    rate q * (b+1-2*a) ≤ c7 q - coeff q a b := by
  by_cases hc : q = 2/3
  · subst q
    norm_num [rate,coeff,c7,c5,c3]
    linarith
  have hv : a = 1 := by
    have hn : c5 q ≠ 0 :=
      div_ne_zero (mul_ne_zero (by linarith) (by intro e; apply hc; linarith)) (by norm_num)
    apply mul_left_cancel₀ hn
    rwa [mul_one]
  rw [hv,rate,if_neg hc,coeff]
  have e := square_correction q h
  apply le_of_eq
  linear_combination (b-1) * e

local notation "τ" => (2 * Real.pi)
local notation "S" => AddCircle τ
local notation "C₀" => C(S, ℂ)
attribute [local instance] positivePeriod

/-- The fourth and sixth invariants together detect the constant potential,
even when the fourth term vanishes for all inputs. -/
theorem Frame.detect {V : C₀} (p : Frame V) (q : ℝ) (hq : q < 1)
    (h4 : c5 q * (fourierCoeff V 0).re = c5 q)
    (h6 : c7 q ≤ coeff q (fourierCoeff V 0).re (rms V ^ 2)) :
    ∀ t, V t = 1 := by
  have v1 : rms (V - fourier 0)^2 =
      rms V ^ 2 + 1 - 2 * (fourierCoeff V 0).re := by
    simpa only [one_smul,norm_one,one_pow,map_one,mul_one] using rms_difference V 1
  have s := stability V p.two
  rw [v1] at s
  have r := bound_from_moments hq h4 s
  rw [← v1] at r
  have z : rms (V - fourier 0) ^ 2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (rate_pos q hq)
    linarith only [r,h6]
  have w : rms (V - fourier 0) = 0 := by nlinarith
  intro t
  rw [sub_eq_zero.mp (rms_zero w),fourier_zero]
end Secant
