module

public import BJ2026.WalkCutoff

/-!
# Convergence of the series of pointwise iterates below the variational threshold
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


theorem VanishingStep.cover (h : VanishingStep m W) (he : 0 < ε) :
    ∃ F, Trial F ∧ ∀ x, walk m W 1 x ≤ ε + F x := by
  obtain ⟨R,hR⟩ := h.vanish ε he
  obtain ⟨D,hD,hb⟩ := h.bound
  let F := (ball (0:Space d) R).indicator (fun _ => D)
  refine ⟨F,⟨measurable_const.indicator measurableSet_ball,
    ⟨D,hD,indicator_le_self _ _⟩,
    ⟨R,fun x hx => indicator_of_notMem (mt mem_ball_zero_iff.mp hx.not_gt) _⟩⟩,fun x => ?_⟩
  rcases lt_or_ge ‖x‖ R with hx|hx
  · unfold F
    rw [indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    exact (hb x).trans le_add_self
  exact (hR x hx).trans le_self_add

theorem scalar_cover {A z w : ℝ≥0∞} (ha : 1 + c*ε*A = A) :
    1 + c*(A*(ε+z)+c*A*w) = A + c*A*(z+c*w) := by
  calc
    _ = (1+c*ε*A) + c*A*(z+c*w) := by ring
    _ = _ := by rw [ha]

theorem partialWalk_cover (h : SymmetricStep m W)
    (hc : c ≠ ∞) (he : c * ε < 1) (hf : ∀ x, walk m W 1 x ≤ ε + F x)
    (n : ℕ) (x : Space d) :
    partialWalk m W c 1 n x ≤ (1-c*ε)⁻¹ + c*(1-c*ε)⁻¹ * partialWalk m W c F n x := by
  let A := (1-c*ε)⁻¹
  have ha : 1 + c*ε*A = A := by simpa only [mul_one] using fixed_scalar he 1
  have hA : A ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr he).ne'
  induction n generalizing x with
  | zero => exact zero_le
  | succ n ih =>
    let B (y : Space d) := c*A*partialWalk m W c F n y
    have hw := walk_mono m W (F := partialWalk m W c 1 n)
      (H := (fun _ => A) + B) ih x
    rw [h.add measurable_const,Pi.add_apply,walk_const _ _ hA] at hw
    unfold B at hw
    rw [walk_mul _ _ _ (ENNReal.mul_ne_top hc hA)] at hw
    have hw' := hw.trans (add_le_add (mul_le_mul_right (hf x) _) le_rfl)
    exact (add_le_add le_rfl (mul_le_mul_right hw' c)).trans_eq (scalar_cover ha)

theorem walk_upper [SFinite m] [IsLocallyFiniteMeasure m]
    (h : VanishingStep m W) (hc : c ≠ ∞) (hr : c * rayleigh m W < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, (∑' n, c^n * iterateStep m W n 1 x) ≤ C := by
  obtain ⟨ε,hε,_,he⟩ := finite_epsilon hc
  obtain ⟨F,hf,hl⟩ := h.cover hε
  obtain ⟨B,hB,hb⟩ := partialWalk_uniform h (hf.L1 m) hc hr
  have ha := ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr he).ne'
  refine ⟨_,ENNReal.add_ne_top.mpr ⟨ha,ENNReal.mul_ne_top (ENNReal.mul_ne_top hc ha) hB⟩,
    fun x => ?_⟩
  rw [partialWalk_tsum h.toSymmetricStep measurable_one hc]
  exact iSup_le fun n => (partialWalk_cover h.toSymmetricStep hc he hl n x).trans
    (add_le_add le_rfl (mul_le_mul_right (hb n x) _))

end BJ2026
