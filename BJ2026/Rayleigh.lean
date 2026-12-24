module

public import BJ2026.SymmetricStep

/-!
# The Rayleigh quotient for a positive symmetric kernel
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

def rayleigh (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) :=
  ⨆ (F : Space d → ℝ≥0∞) (_ : Measurable F) (_ : pairing m F F ≠ ∞),
    pairing m F (walk m W F) / pairing m F F

theorem pairing_sq_le (m : Measure (Space d)) (hf : Measurable F) (hh : Measurable H) :
    pairing m F H ^ 2 ≤ pairing m F F * pairing m H H := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    hf.aemeasurable hh.aemeasurable
  have h' := ENNReal.rpow_le_rpow h zero_lt_two.le
  simp only [one_div] at h'
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le,ENNReal.rpow_inv_rpow zero_lt_two.ne',
    ENNReal.rpow_inv_rpow zero_lt_two.ne'] at h'
  simpa only [pairing,Pi.mul_apply,ENNReal.rpow_two,sq] using h'

theorem pairing_right_bound (m : Measure (Space d)) (F : Space d → ℝ≥0∞)
    (hc : c ≠ ∞) (h : ∀ x, H x ≤ c) :
    pairing m F H ≤ c * ∫⁻ x, F x ∂m := by
  rw [← pairing_one,← pairing_mul m _ _ hc]
  exact pairing_mono _ le_rfl (fun x => by simpa only [Pi.one_apply,mul_one] using h x)

theorem pairing_self_finite {m : Measure (Space d)} (hM : M ≠ ∞) (h : ∀ x, F x ≤ M)
    (hi : (∫⁻ x, F x ∂m) ≠ ∞) : pairing m F F ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hM hi) (pairing_right_bound m F hM h)

theorem mul_le_sum_sq (b c : ℝ≥0∞) : b * c ≤ b * b + c * c := by
  rcases le_total b c with h|h
  · exact (mul_le_mul_left h c).trans le_add_self
  exact (mul_le_mul_right h b).trans le_self_add

theorem rayleigh_le (h : ∀ F : Space d → ℝ≥0∞, Measurable F → pairing m F F ≠ ∞ →
    pairing m F (walk m W F) ≤ c * pairing m F F) : rayleigh m W ≤ c :=
  iSup_le fun F => iSup_le fun hf => iSup_le fun hi => ENNReal.div_le_of_le_mul' ((h F hf hi).trans_eq (mul_comm _ _))

theorem rayleigh_div (W : Space d → Space d → ℝ≥0∞) (hf : Measurable F)
    (hi : pairing m F F ≠ ∞) :
    pairing m F (walk m W F) / pairing m F F ≤ rayleigh m W :=
  le_iSup_of_le F (le_iSup_of_le hf (le_iSup_of_le hi le_rfl))

variable [SFinite m]

theorem SymmetricStep.schur (h : SymmetricStep m W) (hf : Measurable F)
    (hM : M ≠ ∞) (hb : ∀ x, walk m W 1 x ≤ M) :
    pairing m F (walk m W F) ≤ (M+M) * pairing m F F := by
  have hu : Measurable (F*F) := hf.mul hf
  calc
    _ ≤ pairing m (F*F) (walk m W 1) + pairing m 1 (walk m W (F*F)) := by
      rw [pairing,pairing,pairing,← lintegral_add_left (show Measurable (fun x => (F*F) x * walk m W 1 x) from hu.mul (h.map measurable_one))]
      refine lintegral_mono (fun x => ?_)
      change F x * (∫⁻ y, W x y * F y ∂m) ≤
        (F x * F x) * (∫⁻ y, W x y * 1 ∂m) + 1 * (∫⁻ y, W x y * (F y * F y) ∂m)
      rw [one_mul,← lintegral_const_mul _ (show Measurable (fun y => W x y * F y) from
        (h.row _).mul hf),← lintegral_const_mul _ (show Measurable (fun y => W x y * 1) from
        (h.row _).mul measurable_const),← lintegral_add_left
        (show Measurable (fun y => (F x * F x) * (W x y * 1)) from
          measurable_const.mul ((h.row x).mul measurable_const))]
      refine lintegral_mono (fun y => ?_)
      simpa only [mul_add,mul_one,mul_comm,mul_left_comm,mul_assoc] using
        mul_le_mul_right (mul_le_sum_sq (F x) (F y)) (W x y)
    _ ≤ _ := by
      rw [h.dual measurable_one hu,pairing_comm m (walk m W 1),add_mul]
      exact add_le_add (pairing_right_bound m _ hM hb) (pairing_right_bound m _ hM hb)

theorem SymmetricStep.rayleigh_finite (h : SymmetricStep m W) : rayleigh m W ≠ ∞ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hM,hM⟩)
    (rayleigh_le (fun _ hf _ => h.schur hf hM hb))

theorem SymmetricStep.quadratic (h : SymmetricStep m W) (hf : Measurable F)
    (hi : pairing m F F ≠ ∞) : pairing m F (walk m W F) ≤ rayleigh m W * pairing m F F := by
  by_cases hz : pairing m F F = 0
  · obtain ⟨M,hM,hb⟩ := h.bound
    simpa only [hz,mul_zero] using h.schur hf hM hb
  exact (ENNReal.div_le_iff hz hi).mp (rayleigh_div W hf hi)

end BJ2026
