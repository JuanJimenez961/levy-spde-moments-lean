module

public import BJ2026.WalkPartial

/-!
# A uniform pointwise bound for finite sums with bounded, integrable initial data
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}


def rowTail (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (M : ℝ≥0∞) (x : Space d) := ∫⁻ y in {y | M < W x y}, W x y ∂m

structure VanishingStep (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) : Prop
    extends SymmetricStep m W where
  tail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x, rowTail m W M x ≤ ε
  vanish : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → walk m W 1 x ≤ ε

theorem finite_epsilon (hc : c ≠ ∞) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ε ≠ ∞ ∧ c*ε < 1 := by
  have hf := ENNReal.add_ne_top.mpr ⟨hc,ENNReal.one_ne_top⟩
  have hp := (zero_lt_one.trans_le (show 1 ≤ c+1 from le_add_self)).ne'
  refine ⟨(c+1)⁻¹, pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hf),
    ENNReal.inv_ne_top.mpr hp,?_⟩
  rw [← div_eq_mul_inv,ENNReal.div_lt_iff (Or.inl hp) (Or.inr hc),one_mul]
  exact ENNReal.lt_add_right hc one_ne_zero

theorem fixed_scalar (hc : c < 1) (b : ℝ≥0∞) :
    b + c*((1-c)⁻¹*b) = (1-c)⁻¹*b := by
  have hp := (tsub_pos_iff_lt.mpr hc).ne'
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self (a := (1:ℝ≥0∞)) (b := c))
  conv_lhs =>
    lhs
    rw [← one_mul b,← ENNReal.mul_inv_cancel hp hf,mul_assoc]
  rw [← add_mul,tsub_add_cancel_of_le hc.le,one_mul]

theorem walk_pointwise (h : SymmetricStep m W) (hM : M ≠ ∞)
    (hf : Measurable F) (hb : b ≠ ∞) (hu : ∀ y, F y ≤ b) (x : Space d) :
    walk m W F x ≤ walk m W 1 x + M * pairing m F F + b * rowTail m W M x := by
  let D := {y | M < W x y}
  have hd : MeasurableSet D := measurableSet_lt measurable_const (h.row x)
  have hm : Measurable (fun y => W x y + M * (F y * F y)) :=
    (h.row x).add (measurable_const.mul (hf.mul hf))
  simp only [walk,Pi.one_apply,mul_one,pairing,rowTail]
  rw [← lintegral_indicator hd,← lintegral_const_mul' _ _ hb,
    ← lintegral_const_mul' _ _ hM,← lintegral_add_left (h.row x),← lintegral_add_left hm]
  refine lintegral_mono fun y => ?_
  by_cases hy : M < W x y
  · rw [indicator_of_mem (show y ∈ D from hy),mul_comm b]
    exact (mul_le_mul_right (hu y) _).trans le_add_self
  refine le_trans ?_ le_self_add
  have he := mul_le_sum_sq 1 (F y)
  simp only [one_mul] at he
  refine (mul_le_mul_right he (W x y)).trans ?_
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_mul_left (not_lt.mp hy) _)

variable [SFinite m]

theorem partialWalk_uniform (h : VanishingStep m W) (f : BoundedL1 m F)
    (hc : c ≠ ∞) (hr : c * rayleigh m W < 1) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n x, partialWalk m W c F n x ≤ B := by
  obtain ⟨ε,hε,_,he⟩ := finite_epsilon hc
  obtain ⟨M,hM,hm⟩ := h.tail ε hε
  obtain ⟨D,hD,hd⟩ := h.bound
  obtain ⟨L,hL,hl⟩ := f.bound
  let E := ((1-c*rayleigh m W)⁻¹)^2 * pairing m F F
  let A := L + c*(D+M*E)
  let B := (1-c*ε)⁻¹*A
  have hE : E ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr).ne')) f.square
  have hA : A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hL,ENNReal.mul_ne_top hc
    (ENNReal.add_ne_top.mpr ⟨hD,ENNReal.mul_ne_top hM hE⟩)⟩
  have hB : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr he).ne') hA
  refine ⟨B,hB,fun n => ?_⟩
  induction n with
  | zero => exact fun _ => zero_le
  | succ n ih =>
    intro x
    have hp := walk_pointwise h.toSymmetricStep hM (partialWalk_meas h.toSymmetricStep f.meas c n)
      hB ih x
    have h' := hp.trans (add_le_add (add_le_add (hd x) (mul_le_mul_right
      (partialWalk_square h.toSymmetricStep f hc hr n) M)) (mul_le_mul_right (hm x) B))
    refine (add_le_add (hl x) (mul_le_mul_right h' c)).trans_eq ?_
    change L+c*(D+M*E+B*ε) = B
    rw [mul_add c,← add_assoc,mul_comm B ε,← mul_assoc c ε]
    exact fixed_scalar he A

end BJ2026
