import Secant.Coefficients
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Secant
open Set

/-- A maximum over phases can switch maximizer as q varies. -/
def Envelope {ι : Type*} (P : ι → ℝ → ℝ) (G : ℝ → ℝ) (q : ℝ) : Prop :=
  (∀ i, P i q ≤ G q) ∧ (∃ i, P i q = G q)

/-- A common slope bound survives maximization, without differentiating G. -/
theorem envelope_slope {ι : Type*} {P : ι → ℝ → ℝ} {G : ℝ → ℝ}
    {x y c : ℝ} (hx : Envelope P G x) (hy : Envelope P G y)
    (step : ∀ i, P i y ≤ P i x - c * (y-x)) :
    G y ≤ G x - c * (y-x) := by
  obtain ⟨i,hi⟩ := hy.2
  rw [← hi]
  exact (step i).trans (sub_le_sub_right (hx.1 i) _)

/-- A uniform sign off a compact window and uniform descent inside it
give exactly one crossing on the entire open penalty range. -/
theorem crossing {ι : Type*} {P : ι → ℝ → ℝ} {G : ℝ → ℝ} {l r c : ℝ}
    (hl : 0 < l) (hr : r < 1) (hlr : l < r) (hc : 0 < c)
    (env : ∀ q ∈ Ioo (0:ℝ) 1, Envelope P G q)
    (con : ContinuousOn G (Icc l r))
    (left : ∀ i, ∀ q ∈ Ioc (0:ℝ) l, 0 < P i q)
    (right : ∀ i, ∀ q ∈ Ico r (1:ℝ), P i q < 0)
    (slope : ∀ i, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      P i y ≤ P i x - c * (y-x)) :
    ∃! q, q ∈ Ioo (0:ℝ) 1 ∧ G q = 0 := by
  have sub : ∀ q ∈ Icc l r, q ∈ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨hl.trans_le h.1, h.2.trans_lt hr⟩
  have pos : ∀ q ∈ Ioc (0:ℝ) l, 0 < G q := by
    intro q h
    obtain ⟨i,hi⟩ := (env q ⟨h.1,h.2.trans_lt (hlr.trans hr)⟩).2
    exact hi ▸ left i q h
  have neg : ∀ q ∈ Ico r (1:ℝ), G q < 0 := by
    intro q h
    obtain ⟨i,hi⟩ := (env q ⟨(hl.trans hlr).trans_le h.1,h.2⟩).2
    exact hi ▸ right i q h
  have dec : StrictAntiOn G (Icc l r) := by
    intro x hx y hy hxy
    have k := envelope_slope (env x (sub x hx)) (env y (sub y hy))
      (c:=c) (fun i => slope i x hx y hy hxy)
    exact k.trans_lt (sub_lt_self _ (mul_pos hc (sub_pos.mpr hxy)))
  obtain ⟨q,hq,hz⟩ := intermediate_value_Ioo' hlr.le con
    (show 0 ∈ Ioo (G r) (G l) from ⟨neg r ⟨le_rfl,hr⟩,pos l ⟨hl,le_rfl⟩⟩)
  have qi : q ∈ Icc l r := ⟨hq.1.le,hq.2.le⟩
  refine ⟨q,⟨sub q qi,hz⟩,?_⟩
  rintro t ⟨ht,h0⟩
  have ti : t ∈ Icc l r := by
    constructor
    · by_contra! h
      exact (ne_of_gt (pos t ⟨ht.1,h.le⟩)) h0
    · by_contra! h
      exact (ne_of_lt (neg t ⟨h.le,ht.2⟩)) h0
  exact dec.injOn ti qi (h0.trans hz.symm)

/-- Rescale the gap by rho²/(L h⁴). The second variable e is (2π/n)². -/
def trend (a b e q : ℝ) :=
  (1-a)*(2-3*q)/480 + e*((17-60*q+45*q^2)*(1-b)/40320 +
    32*((2-3*q)/480)^2*(b-a^2))

def displacement (a b : ℝ) := (b-1)/(84*(1-a))

theorem pivot (a b e : ℝ) : trend a b e (2/3) = e*(b-1)/13440 := by
  unfold trend
  ring

theorem displacement_floor {a b : ℝ} (ha : a < 1) (s : b+1-2*a ≤ 17*(b-1)) :
    1/672 ≤ displacement a b := by
  unfold displacement
  apply (le_div_iff₀ (by linarith : 0 < 84*(1-a))).mpr
  linarith

theorem shift_identity {a : ℝ} (ha : a < 1) (b e q : ℝ) :
    (1-a)*(2-3*q)/480 + e*(b-1)/13440 =
      (1-a)/160*(2/3+e*displacement a b-q) := by
  unfold displacement
  have hn : 1-a ≠ 0 := (sub_pos.mpr ha).ne'
  field_simp
  ring

/-- For any zero, a uniform remainder estimate gives a location estimate. -/
theorem shift_bound {a b e q R : ℝ} (ha : a < 1)
    (approx : |(1-a)*(2-3*q)/480 + e*(b-1)/13440| ≤ R) :
    |q-(2/3+e*displacement a b)| ≤ 160*R/(1-a) := by
  have hn := sub_pos.mpr ha
  rw [shift_identity ha,abs_mul,abs_of_pos (by positivity : 0 < (1-a)/160)] at approx
  rw [abs_sub_comm,le_div_iff₀ hn]
  linarith only [approx]
/-- A quantitative version for the actual maximum over the phase.
It uses only the values at the maximizing phase of a zero. -/
theorem root_control {ι : Type*} {P : ι → ℝ → ℝ} {G : ℝ → ℝ}
    {a b e q R M K : ℝ} {H : ℝ → ℝ}
    (ha : a < 1) (he : 0 ≤ e) (hk : 0 ≤ K)
    (env : Envelope P G q) (zero : G q = 0)
    (approx : ∀ i, |P i q - ((1-a)*(2-3*q)/480 + e*H q)| ≤ R)
    (size : |H q| ≤ M) (lip : |H q - (b-1)/13440| ≤ K*|q-2/3|) :
    |q-(2/3+e*displacement a b)| ≤
      160*(R+e*(K*(160*(R+e*M)/(1-a))))/(1-a) := by
  obtain ⟨i,hi⟩ := env.2
  have rem := approx i
  rw [hi,zero,zero_sub,abs_neg] at rem
  let X := (1-a)*(2-3*q)/480
  change |X + e * H q| ≤ R at rem
  have first : |X| ≤ R + e*M := by
    calc
      |X| = |(X+e*H q)-e*H q| := by rw [add_sub_cancel_right]
      _ ≤ |X+e*H q| + |e*H q| := abs_sub _ _
      _ ≤ R+e*M := by
        rw [abs_mul,abs_of_nonneg he]
        exact add_le_add rem (mul_le_mul_of_nonneg_left size he)
  have loc : |q-2/3| ≤ 160*(R+e*M)/(1-a) := by
    have j := shift_bound (a:=a) (b:=1) (e:=0) (q:=q) (R:=R+e*M) ha
    apply (by simpa using j : |X| ≤ R+e*M → |q-2/3| ≤ 160*(R+e*M)/(1-a))
    exact first
  apply shift_bound ha
  calc
    _ = |(X + e * H q) - e * (H q - (b-1)/13440)| := by unfold X; ring_nf
    _ ≤ |X + e * H q| + |e * (H q - (b-1)/13440)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg he]
      exact add_le_add rem (mul_le_mul_of_nonneg_left
        (lip.trans (mul_le_mul_of_nonneg_left loc hk)) he)
end Secant
