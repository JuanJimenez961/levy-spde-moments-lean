module

public import BJ2026.Transfer

/-!
# Signed spatial integrands

Tonelli is applied to the absolute pair first. The real density used
in the Bochner integral is the real-valued version of the extended nonnegative
representative. On its infinite set the product has zero weight almost
everywhere by the finite plus-energy condition.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ F G : Space d → ℝ}

theorem auto_toReal (hk : Measurable κ) (hn : ∀ w, 0 ≤ κ w) (y z : Space d) :
    (auto κ (y-z)).toReal = ∫ w, κ (w-y) * κ (w-z) := by
  rw [← auto_sub,integral_eq_lintegral_of_nonneg_ae]
  · simp only [Real.eNorm_of_nonneg (hn _),ENNReal.ofReal_mul (hn _)]
  · exact ae_of_all _ fun _ => mul_nonneg (hn _) (hn _)
  · exact ((hk.comp (measurable_id.sub measurable_const)).mul
      (hk.comp (measurable_id.sub measurable_const))).aestronglyMeasurable

def spatialPlus (κ : Space d → ℝ) (μ ν : Measure (Space d)) (F G : Space d → ℝ) :=
  ∫⁻ y, ∫⁻ z, ‖F y‖ₑ * ‖G z‖ₑ * auto κ (y-z) ∂ν ∂μ

def spConv (κ : Space d → ℝ) (μ : Measure (Space d)) (F : Space d → ℝ) (w : Space d) :=
  ∫ y, F y * κ (w-y) ∂μ

theorem spConv_meas (μ : Measure (Space d)) [SFinite μ] (hk : Measurable κ)
    (hf : Measurable F) : Measurable (spConv κ μ F) :=
  (((hf.comp measurable_snd).mul (hk.comp
    (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

variable {μ ν : Measure (Space d)} [SFinite μ] [SFinite ν]

/-- Absolute integrability and the signed form of the autocorrelation identity. -/
theorem signed_pair (hk : Measurable κ) (hn : ∀ w, 0 ≤ κ w)
    (hf : Measurable F) (hg : Measurable G) (he : spatialPlus κ μ ν F G ≠ ∞) :
    Integrable (fun w => spConv κ μ F w * spConv κ ν G w) ∧
    Integrable (fun a : Space d × Space d => F a.1 * G a.2 * (auto κ (a.1-a.2)).toReal)
      (μ.prod ν) ∧
    (∫ w, spConv κ μ F w * spConv κ ν G w) =
      ∫ y, ∫ z, F y * G z * (auto κ (y-z)).toReal ∂ν ∂μ := by
  let H (w : Space d) (a : Space d × Space d) :=
    (F a.1 * κ (w-a.1)) * (G a.2 * κ (w-a.2))
  have hm : Measurable (Function.uncurry H) :=
    ((hf.comp measurable_snd.fst).mul (hk.comp (measurable_fst.sub measurable_snd.fst))).mul
      ((hg.comp measurable_snd.snd).mul (hk.comp (measurable_fst.sub measurable_snd.snd)))
  have hi : Integrable (Function.uncurry H) (volume.prod (μ.prod ν)) := by
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
    have hm' : Measurable (fun a => ∫⁻ w, ‖H w a‖ₑ) := hm.eNorm.lintegral_prod_left'
    rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
    change (∫⁻ a, ∫⁻ w, ‖H w a‖ₑ ∂volume ∂μ.prod ν) < ∞
    rw [lintegral_prod _ hm'.aemeasurable]
    refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.mpr he)
    unfold spatialPlus
    refine lintegral_congr fun y => lintegral_congr fun z => ?_
    have ha : Measurable (fun w => ‖κ (w-y)‖ₑ * ‖κ (w-z)‖ₑ) :=
      (hk.comp (measurable_id.sub measurable_const)).eNorm.mul
        (hk.comp (measurable_id.sub measurable_const)).eNorm
    rw [← auto_sub,← lintegral_const_mul _ ha]
    simp only [H,eNorm_mul]
    exact lintegral_congr fun _ => mul_mul_mul_comm _ _ _ _
  have hl (w) : spConv κ μ F w * spConv κ ν G w = ∫ a, H w a ∂μ.prod ν :=
    (integral_prod_mul (fun y => F y * κ (w-y)) (fun z => G z * κ (w-z))).symm
  have hr (a : Space d × Space d) :
      F a.1 * G a.2 * (auto κ (a.1-a.2)).toReal = ∫ w, H w a := by
    rw [auto_toReal hk hn,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)
  have hright : Integrable
      (fun a : Space d × Space d => F a.1 * G a.2 * (auto κ (a.1-a.2)).toReal)
      (μ.prod ν) := by
    simp_rw [hr]
    exact hi.integral_prod_right
  refine ⟨?_,hright,?_⟩
  · simp_rw [hl]
    exact hi.integral_prod_left
  · rw [← integral_prod _ hright]
    simp_rw [hl,hr]
    exact integral_integral_swap hi

end BJ2026
