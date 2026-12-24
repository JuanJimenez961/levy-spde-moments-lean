module

public import BJ2026.WalkLower

/-!
# Finite sums of iterates and their uniform square-integral bound below the Rayleigh threshold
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


def partialWalk (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (c : ℝ≥0∞) (F : Space d → ℝ≥0∞) : ℕ → Space d → ℝ≥0∞
  | 0 => 0
  | n+1 => F + (fun x => c * walk m W (partialWalk m W c F n) x)

theorem partialWalk_le (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (c : ℝ≥0∞) (F : Space d → ℝ≥0∞) (n : ℕ) :
    partialWalk m W c F n ≤ partialWalk m W c F (n+1) := by
  induction n with
  | zero => exact fun x => zero_le
  | succ n ih =>
    exact fun x => add_le_add le_rfl (mul_le_mul_right (walk_mono m W ih x) _)

theorem walk_zero (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) :
    walk m W 0 = 0 := by ext; simp [walk]

theorem linear_absorb {A C : ℝ≥0∞} (hA : A ≠ ∞) (hc : c < 1)
    (h : A ≤ C + c*A) : A ≤ (1-c)⁻¹ * C := by
  have hp := (tsub_pos_iff_lt.mpr hc).ne'
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self (a := (1:ℝ≥0∞)) (b := c))
  rw [← ENNReal.mul_le_mul_iff_right hp hf,← mul_assoc,ENNReal.mul_inv_cancel hp hf,one_mul,
    ENNReal.sub_mul (fun _ _ => hA),one_mul]
  exact tsub_le_iff_right.mpr h

theorem square_absorb {A L B : ℝ≥0∞} (hA : A ≠ ∞) (hc : c < 1)
    (h : A ≤ L + c*A) (hl : L^2 ≤ A*B) : A ≤ ((1-c)⁻¹)^2 * B := by
  by_cases hz : A = 0
  · rw [hz]; exact zero_le
  have e := pow_le_pow_left₀ zero_le (linear_absorb hA hc h) 2
  rw [sq A,mul_pow] at e
  apply (ENNReal.mul_le_mul_iff_right hz hA).mp
  exact e.trans ((mul_le_mul_right hl _).trans_eq (mul_left_comm _ _ _))

variable [SFinite m]

theorem partialWalk_meas (h : SymmetricStep m W) (hf : Measurable F) (c : ℝ≥0∞) (n : ℕ) :
    Measurable (partialWalk m W c F n) := by
  induction n with
  | zero => exact measurable_zero
  | succ n ih => exact hf.add (measurable_const.mul (h.map ih))

theorem partialWalk_step (h : SymmetricStep m W) (hf : Measurable F)
    (hc : c ≠ ∞) (n : ℕ) :
    partialWalk m W c F (n+1) = partialWalk m W c F n +
      (fun x => c^n * iterateStep m W n F x) := by
  induction n with
  | zero => funext x; simp [partialWalk,walk_zero,iterateStep_zero]
  | succ n ih =>
    conv_lhs => rw [partialWalk,ih,h.add (partialWalk_meas h hf c n),
      walk_mul _ _ _ (ENNReal.pow_ne_top hc)]
    rw [iterateStep_succ]
    funext x
    simp only [partialWalk,Pi.add_apply,pow_succ]
    ring

theorem partialWalk_sum (h : SymmetricStep m W) (hf : Measurable F)
    (hc : c ≠ ∞) (n : ℕ) (x : Space d) :
    (∑ j ∈ Finset.range n, c^j * iterateStep m W j F x) = partialWalk m W c F n x := by
  induction n with
  | zero => simp [partialWalk]
  | succ n ih => rw [Finset.sum_range_succ,ih,partialWalk_step h hf hc]; rfl

theorem partialWalk_tsum (h : SymmetricStep m W) (hf : Measurable F) (hc : c ≠ ∞)
    (x : Space d) :
    (∑' j, c^j * iterateStep m W j F x) = ⨆ n, partialWalk m W c F n x := by
  simp_rw [ENNReal.tsum_eq_iSup_nat,partialWalk_sum h hf hc]

theorem partialWalk_L1 (h : SymmetricStep m W) (f : BoundedL1 m F) (hc : c ≠ ∞) (n : ℕ) :
    BoundedL1 m (partialWalk m W c F n) := by
  induction n with
  | zero => exact ⟨measurable_zero,⟨0,ENNReal.zero_ne_top,fun _ => le_rfl⟩,by simp [partialWalk]⟩
  | succ n ih => exact f.add ((ih.walk h).mul hc)

theorem partialWalk_square (h : SymmetricStep m W) (f : BoundedL1 m F)
    (hc : c ≠ ∞) (hr : c * rayleigh m W < 1) (n : ℕ) :
    pairing m (partialWalk m W c F n) (partialWalk m W c F n) ≤
      ((1-c*rayleigh m W)⁻¹)^2 * pairing m F F := by
  have hy := partialWalk_L1 h f hc n
  refine square_absorb hy.square hr ?_ (pairing_sq_le m hy.meas f.meas)
  refine (pairing_mono m le_rfl (partialWalk_le m W c F n)).trans ?_
  rw [partialWalk,pairing_add m hy.meas f.meas,pairing_mul _ _ _ hc,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_right (h.quadratic hy.meas hy.square) _)

end BJ2026
