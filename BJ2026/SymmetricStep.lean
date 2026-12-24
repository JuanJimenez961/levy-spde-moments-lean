module

public import BJ2026.Dalang

/-!
# A symmetric integral kernel and its nonnegative quadratic form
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

def walk (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (F : Space d → ℝ≥0∞) (x : Space d) := ∫⁻ y, W x y * F y ∂m

def pairing (m : Measure (Space d)) (F H : Space d → ℝ≥0∞) := ∫⁻ x, F x * H x ∂m

structure SymmetricStep (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry W)
  symm : ∀ x y, W x y = W y x
  bound : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x, walk m W 1 x ≤ M

theorem pairing_comm (m : Measure (Space d)) (F H : Space d → ℝ≥0∞) :
    pairing m F H = pairing m H F := by
  unfold pairing
  exact lintegral_congr fun _ => mul_comm _ _

theorem pairing_mono (m : Measure (Space d)) (hf : F ≤ H) (hu : U ≤ V) :
    pairing m F U ≤ pairing m H V := lintegral_mono (fun x => mul_le_mul' (hf x) (hu x))

theorem pairing_add (m : Measure (Space d)) (hf : Measurable F) (hh : Measurable H)
    (U : Space d → ℝ≥0∞) : pairing m F (H+U) = pairing m F H + pairing m F U := by
  simp only [pairing,Pi.add_apply,mul_add]
  exact lintegral_add_left (hf.mul hh) _

theorem pairing_mul (m : Measure (Space d)) (F H : Space d → ℝ≥0∞) (hc : c ≠ ∞) :
    pairing m F (fun x => c * H x) = c * pairing m F H := by
  rw [pairing,pairing,← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

theorem pairing_one (m : Measure (Space d)) (F : Space d → ℝ≥0∞) :
    pairing m F 1 = ∫⁻ x, F x ∂m := by simp [pairing]

theorem walk_mono (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) (h : F ≤ H) :
    walk m W F ≤ walk m W H :=
  fun _ => lintegral_mono (fun y => mul_le_mul_right (h y) _)

theorem walk_mul (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (F : Space d → ℝ≥0∞) (hc : c ≠ ∞) :
    walk m W (fun y => c * F y) = fun x => c * walk m W F x := by
  funext x
  exact pairing_mul m _ _ hc

theorem SymmetricStep.row (h : SymmetricStep m W) (x : Space d) : Measurable (W x) :=
  h.meas.comp measurable_prodMk_left

theorem SymmetricStep.add (h : SymmetricStep m W) (hf : Measurable F) (H : Space d → ℝ≥0∞) :
    walk m W (F+H) = walk m W F + walk m W H :=
  funext fun x => pairing_add m (h.row x) hf H

theorem SymmetricStep.finite (h : SymmetricStep m W) (x : Space d) :
    walk m W 1 x ≠ ∞ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  exact ne_top_of_le_ne_top hM (hb x)

theorem walk_const (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (hc : c ≠ ∞) : walk m W (fun _ => c) = fun x => c * walk m W 1 x := by
  simpa only [Pi.one_apply,mul_one] using walk_mul m W 1 hc

variable [SFinite m]

theorem SymmetricStep.map (h : SymmetricStep m W) (hf : Measurable F) :
    Measurable (walk m W F) :=
  (h.meas.mul (hf.comp measurable_snd)).lintegral_prod_right'

theorem SymmetricStep.dual (h : SymmetricStep m W) (hf : Measurable F) (hu : Measurable U) :
    pairing m F (walk m W U) = pairing m (walk m W F) U := by
  have hm : Measurable (Function.uncurry (fun x y => F x * (W x y * U y))) :=
    (hf.comp measurable_fst).mul (h.meas.mul (hu.comp measurable_snd))
  calc
    _ = ∫⁻ x, ∫⁻ y, F x * (W x y * U y) ∂m ∂m := by
      apply lintegral_congr
      intro x
      exact (lintegral_const_mul _ ((h.row x).mul hu)).symm
    _ = ∫⁻ y, ∫⁻ x, F x * (W x y * U y) ∂m ∂m :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      refine lintegral_congr fun y => ?_
      change _ = (∫⁻ x, W y x * F x ∂m) * U y
      rw [← lintegral_mul_const _ (show Measurable (fun x => W y x * F x) from (h.row y).mul hf)]
      refine lintegral_congr fun x => ?_
      rw [h.symm x y]
      ring

theorem SymmetricStep.L1 (h : SymmetricStep m W) (hf : Measurable F)
    (hi : (∫⁻ x, F x ∂m) ≠ ∞) : (∫⁻ x, walk m W F x ∂m) ≠ ∞ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  rw [← pairing_one,← h.dual hf measurable_one]
  exact ne_top_of_le_ne_top ((lintegral_mul_const' M _ hM).trans_ne
    (ENNReal.mul_ne_top hi hM)) (lintegral_mono fun x => mul_le_mul_right (hb x) _)

end BJ2026
