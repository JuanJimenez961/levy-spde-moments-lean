module

public import BJ2026.Modulation

/-!
# A spatial autocorrelation at nonzero displacement
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}

def gap (r : Space d) (p : Space d × Space d) := r-p.1+p.2

theorem gap_meas (r : Space d) : Measurable (gap r) :=
  (measurable_const.sub measurable_fst).add measurable_snd

def windowMass (μ : Measure (Space d)) (κ : Space d → ℝ) (w : Space d) :=
  ∫⁻ v, ‖κ (w-v)‖ₑ ∂μ

theorem windowMass_meas [SFinite μ] (hk : Measurable κ) : Measurable (windowMass μ κ) :=
  (hk.comp (measurable_fst.sub measurable_snd)).eNorm.lintegral_prod_right'

theorem windowMass_cross [SFinite μ] (hk : Measurable κ) (hc : spatialCost μ κ ≠ ∞)
    (r : Space d) :
    (∫⁻ w, windowMass μ κ w * windowMass μ κ (w-r)) ≠ ∞ := by
  have hh : (∫⁻ w, windowMass μ κ (w-r) ^ (2:ℝ)) = spatialCost μ κ :=
    lintegral_sub_right_eq_self (fun w => windowMass μ κ w ^ (2:ℝ)) r
  have h0 : (∫⁻ w, windowMass μ κ w ^ (2:ℝ) + windowMass μ κ (w-r) ^ (2:ℝ)) ≠ ∞ := by
    rw [lintegral_add_left ((windowMass_meas hk).pow_const _),hh]
    exact ENNReal.add_ne_top.mpr ⟨hc,hc⟩
  refine ne_top_of_le_ne_top h0 (lintegral_mono fun w => ?_)
  simp only [ENNReal.rpow_two,sq]
  rcases le_total (windowMass μ κ w) (windowMass μ κ (w-r)) with ha | ha
  · exact (mul_le_mul_left ha _).trans le_add_self
  · exact (mul_le_mul_right ha _).trans le_self_add

def gapProduct (κ : Space d → ℝ) (r w : Space d) (p : Space d × Space d) :=
  κ (w-p.1) * κ (w-r-p.2)

theorem gapProduct_meas (hk : Measurable κ) (r : Space d) :
    Measurable (Function.uncurry (gapProduct κ r)) :=
  (hk.comp (measurable_fst.sub measurable_snd.fst)).mul
    (hk.comp ((measurable_fst.sub measurable_const).sub measurable_snd.snd))

theorem gapProduct_norm (κ : Space d → ℝ) (r : Space d) (p : Space d × Space d) :
    (∫⁻ w, ‖gapProduct κ r w p‖ₑ) = auto κ (gap r p) := by
  rw [← auto_even κ,show -gap r p = p.1-(r+p.2) by unfold gap; abel,← auto_sub]
  simp only [gapProduct,eNorm_mul,sub_add_eq_sub_sub]

theorem gapProduct_int (hk : Measurable κ) (hn : ∀ w, 0 ≤ κ w)
    (r : Space d) (p : Space d × Space d) :
    (∫ w, gapProduct κ r w p) = (auto κ (gap r p)).toReal := by
  rw [← auto_even κ,show -gap r p = p.1-(r+p.2) by unfold gap; abel,auto_toReal hk hn]
  simp only [gapProduct,sub_add_eq_sub_sub]

variable [SFinite μ]

theorem gapProduct_integrable (hk : Measurable κ) (hc : spatialCost μ κ ≠ ∞) (r : Space d) :
    Integrable (Function.uncurry (gapProduct κ r)) (volume.prod (μ.prod μ)) := by
  have hm := gapProduct_meas hk r
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  refine lt_of_eq_of_lt (b := ∫⁻ w, windowMass μ κ w * windowMass μ κ (w-r))
    (lintegral_congr fun w => ?_) (lt_top_iff_ne_top.mpr (windowMass_cross hk hc r))
  have h (z : Space d) : Measurable (fun v => ‖κ (z-v)‖ₑ) :=
    (hk.comp (measurable_const.sub measurable_id)).eNorm
  simp only [Function.uncurry,gapProduct,eNorm_mul]
  exact lintegral_prod_mul (h w).aemeasurable (h (w-r)).aemeasurable

theorem gap_auto_finite (hk : Measurable κ) (hc : spatialCost μ κ ≠ ∞) (r : Space d) :
    (∫⁻ p, auto κ (gap r p) ∂μ.prod μ) ≠ ∞ := by
  have h := (hasFiniteIntegral_def _ _).mp (gapProduct_integrable hk hc r).2
  rw [lintegral_prod_symm _ (gapProduct_meas hk r).eNorm.aemeasurable] at h
  simpa only [Function.uncurry_apply_pair,gapProduct_norm] using h.ne

theorem gram_modulated (μ : Measure (Space d)) [SFinite μ]
    (κ : Space d → ℝ) (r ζ w : Space d) :
    (∫ p, phase (gap r p) ζ * (gapProduct κ r w p : ℂ) ∂μ.prod μ) =
    phase r ζ * (modConv μ κ ζ (w-r) * conj (modConv μ κ ζ w)) := by
  let F (x y : Space d) := phase y ζ * (κ (x-y) : ℂ)
  change _ = phase r ζ * ((∫ y, F (w-r) y ∂μ) * conj (∫ y, F w y ∂μ))
  rw [← integral_conj,mul_comm (∫ y, F (w-r) y ∂μ),← integral_prod_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [F,map_mul,Complex.conj_ofReal,gapProduct,Complex.ofReal_mul,gap,phase_add,phase_sub]
  ring

theorem spatial_character (b : RapidMeasure μ) (a : SpectralPair κ h)
    (hn : ∀ v, 0 ≤ κ v) (hc : spatialCost μ κ ≠ ∞) (r ζ : Space d) :
    (∫ ξ, phase r (ξ+ζ) * ((freqWeight μ h ζ ξ).toReal : ℂ)) =
      ∫ p, phase (gap r p) ζ * ((auto κ (gap r p)).toReal : ℂ) ∂μ.prod μ := by
  let H (w : Space d) (p : Space d × Space d) := phase (gap r p) ζ * (gapProduct κ r w p : ℂ)
  have hm : Measurable (Function.uncurry H) :=
    (phase_continuous.measurable.comp (((gap_meas r).comp measurable_snd).prodMk
      measurable_const)).mul (Complex.continuous_ofReal.measurable.comp (gapProduct_meas a.kernel.1 r))
  have hi : Integrable (Function.uncurry H) (volume.prod (μ.prod μ)) := by
    refine (gapProduct_integrable a.kernel.1 hc r).mono hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by simp [Function.uncurry,H]
  rw [modConv_correlation b a hc,← integral_const_mul]
  have h₁ (w) : phase r ζ * (modConv μ κ ζ (w-r) * conj (modConv μ κ ζ w)) =
      ∫ p, H w p ∂μ.prod μ := (gram_modulated μ κ r ζ w).symm
  simp_rw [h₁]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [H,integral_const_mul,integral_complex_ofReal,gapProduct_int a.kernel.1 hn]

end BJ2026
