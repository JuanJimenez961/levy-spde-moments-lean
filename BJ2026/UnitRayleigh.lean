module

public import BJ2026.SpectralRate

/-!
# Normalization of the quadratic form to the unit sphere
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

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

def unitRayleigh (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) :=
  ⨆ (F : Space d → ℝ≥0∞) (_ : Measurable F) (_ : ∀ x, F x ≠ ∞)
    (_ : pairing m F F = 1), pairing m F (walk m W F)

theorem unitRayleigh_le (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) :
    unitRayleigh m W ≤ rayleigh m W := by
  refine iSup_le fun F => iSup_le fun hf => iSup_le fun _ => iSup_le fun he => ?_
  simpa only [he,div_one] using rayleigh_div W hf (he.trans_ne ENNReal.one_ne_top)

theorem unitRayleigh_test (W : Space d → Space d → ℝ≥0∞) (hf : Measurable F)
    (hi : ∀ x, F x ≠ ∞) (he : pairing m F F = 1) :
    pairing m F (walk m W F) ≤ unitRayleigh m W :=
  le_iSup_of_le F (le_iSup_of_le hf (le_iSup_of_le hi (le_iSup_of_le he le_rfl)))

theorem pairing_scale (m : Measure (Space d)) (F H : Space d → ℝ≥0∞) (hc : c ≠ ∞) :
    pairing m (fun x => c*F x) (fun x => c*H x) = c*c*pairing m F H := by
  rw [pairing_mul m _ _ hc,pairing_comm,pairing_mul m _ _ hc,pairing_comm,mul_assoc]

theorem unit_multiplier (hp : 0 < c) (hi : c ≠ ∞) :
    ∃ v : ℝ≥0∞, 0 < v ∧ v ≠ ∞ ∧ v*v*c = 1 := by
  refine ⟨c^(-1/2:ℝ),ENNReal.rpow_pos hp hi,
    by rw [neg_div,ENNReal.rpow_neg]; exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hp hi).ne',?_⟩
  rw [← ENNReal.rpow_add _ _ hp.ne' hi,show (-1/2:ℝ)+(-1/2:ℝ) = -1 by ring,
    ENNReal.rpow_neg_one,ENNReal.inv_mul_cancel hp.ne' hi]

theorem SymmetricStep.unit [IsLocallyFiniteMeasure m] (B : SymmetricStep m W) :
    unitRayleigh m W = rayleigh m W := by
  refine le_antisymm (unitRayleigh_le _ _) ?_
  by_contra! hb
  obtain ⟨F,hf,hp,he⟩ := B.trial_witness hb
  obtain ⟨v,hv,hi,hu⟩ := unit_multiplier hp (hf.square m)
  obtain ⟨M,hM,hb⟩ := hf.bound
  have h₁ := unitRayleigh_test (m := m) W (F := fun x => v*F x)
    (measurable_const.mul hf.meas)
    (fun x => ENNReal.mul_ne_top hi (ne_top_of_le_ne_top hM (hb x)))
    ((pairing_scale m F F hi).trans hu)
  rw [walk_mul m W _ hi,pairing_scale m _ _ hi] at h₁
  have h₂ := (ENNReal.mul_lt_mul_iff_right (mul_ne_zero hv.ne' hv.ne')
    (ENNReal.mul_ne_top hi hi)).mpr he
  rw [mul_left_comm _ (unitRayleigh m W),hu,mul_one] at h₂
  exact h₂.not_ge h₁

theorem pairing_walk_integral [SFinite m] (hw : Measurable (Function.uncurry W))
    (hf : Measurable F) :
    pairing m F (walk m W F) = ∫⁻ x, ∫⁻ y, F x * F y * W x y ∂m ∂m := by
  refine lintegral_congr fun x => ?_
  have hm : Measurable (W x) := hw.comp measurable_prodMk_left
  rw [walk,← lintegral_const_mul _ (show Measurable (fun y => W x y * F y) from hm.mul hf)]
  exact lintegral_congr fun y => by ring

end BJ2026
