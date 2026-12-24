module

public import BJ2026.FieldNorm

/-!
# Minkowski and dominated convergence for integrals of random fields
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {A Ω ι : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {μ : Measure A} {P : Measure Ω} {F H : A × Ω → ℝ} {p : ℝ} {M : A → ℝ≥0∞}

def avg (μ : Measure A) (F : A × Ω → ℝ) (ω : Ω) := ∫ y, F (y,ω) ∂μ

theorem avg_meas [SFinite μ] (h : Measurable F) : Measurable (avg μ F) :=
  h.stronglyMeasurable.integral_prod_left'.measurable

theorem pnorm_meas [SFinite P] (h : Measurable F) (hp : 0 < p) :
    Measurable fun y => pnorm P p (fun ω => F (y,ω)) := by
  rw [funext (fun y => pnorm_eq (P := P) (f := fun ω => F (y,ω)) hp (h.comp (measurable_prodMk_left (x := y))).aemeasurable)]
  exact ((h.eNorm.pow_const p).lintegral_prod_right').pow_const _

theorem pnorm_integral [SigmaFinite P] [SFinite μ] (h : Measurable F) (hp : 1 ≤ p) :
    pnorm P p (avg μ F) ≤ ∫⁻ y, pnorm P p (fun ω => F (y,ω)) ∂μ := by
  have hp' := zero_lt_one.trans_le hp
  rw [pnorm_le hp' (avg_meas h).aemeasurable]
  rw [funext (fun y => pnorm_eq (P := P) (f := fun ω => F (y,ω)) hp' (h.comp (measurable_prodMk_left (x := y))).aemeasurable)]
  exact le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow
    (eNorm_integral_le_lintegral_eNorm _) hp'.le)
    (minkowski_power hp (h.comp measurable_swap).eNorm)

theorem avg_integrable [IsProbabilityMeasure P] (h : Measurable F) (hp : 1 ≤ p)
    (hm : (∫⁻ y, M y ∂μ) ≠ ∞)
    (hb : ∀ᵐ y ∂μ, pnorm P p (fun ω => F (y,ω)) ≤ M y) :
    Integrable F (μ.prod P) := by
  refine ⟨h.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
  rw [lintegral_prod _ h.eNorm.aemeasurable]
  apply lt_top_iff_ne_top.mpr
  apply ne_top_of_le_ne_top hm
  apply lintegral_mono_ae
  filter_upwards [hb] with y hy
  have ht := (pnorm_lower hp (P := P) (f := fun ω => F (y,ω))).trans hy
  rw [pnorm_eq (f := fun ω => F (y,ω)) zero_lt_one (h.comp measurable_prodMk_left).aemeasurable] at ht
  simpa only [inv_one,moment,ENNReal.rpow_one] using ht

theorem avg_sub [SFinite μ] [SFinite P] (hf : Integrable F (μ.prod P))
    (hg : Integrable H (μ.prod P)) :
    avg μ (F-H) =ᵐ[P] avg μ F - avg μ H := by
  filter_upwards [hf.prod_left_ae,hg.prod_left_ae] with ω h1 h2
  exact integral_sub h1 h2

theorem avg_pnorm_sub [SFinite μ] [IsProbabilityMeasure P]
    (hf : Measurable F) (hg : Measurable H) (hp : 1 ≤ p)
    (hF : Integrable F (μ.prod P)) (hH : Integrable H (μ.prod P)) :
    pnorm P p (avg μ F - avg μ H) ≤
      ∫⁻ y, pnorm P p (fun ω => F (y,ω) - H (y,ω)) ∂μ := by
  rw [← pnorm_congr _ (avg_sub hF hH)]
  exact pnorm_integral (hf.sub hg) hp

theorem en_dominated_zero {l : Filter ι} [l.IsCountablyGenerated] {f : ι → A → ℝ≥0∞}
    (hF : ∀ᶠ i in l, Measurable (f i))
    (hM : (∫⁻ y, M y ∂μ) ≠ ∞)
    (hb : ∀ᶠ i in l, ∀ᵐ y ∂μ, f i y ≤ M y)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun i => f i y) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ y, f i y ∂μ) l (𝓝 0) := by
  simpa only [lintegral_zero] using
    tendsto_lintegral_filter_of_dominated_convergence M hF hb hM ht

theorem avg_tendsto [SFinite μ] [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {B : ι → A × Ω → ℝ} (hf : Measurable F)
    (hg : ∀ i, Measurable (B i)) (hp : 1 ≤ p) (hM : (∫⁻ y, M y ∂μ) ≠ ∞)
    (hF : ∀ᵐ y ∂μ, pnorm P p (fun ω => F (y,ω)) ≤ M y)
    (hb : ∀ᶠ i in l, ∀ᵐ y ∂μ, pnorm P p (fun ω => B i (y,ω)) ≤ M y)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun i => pnorm P p (fun ω => B i (y,ω) - F (y,ω))) l (𝓝 0)) :
    Tendsto (fun i => pnorm P p (avg μ (B i) - avg μ F)) l (𝓝 0) := by
  have h := avg_integrable hf hp hM hF
  have hM' : (∫⁻ y, M y + M y ∂μ) ≠ ∞ := by
    simp_rw [← two_mul]
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hM
  refine en_zero_le (en_dominated_zero (f := fun i y =>
    pnorm P p (fun ω => B i (y,ω) - F (y,ω))) ?_ hM' ?_ ht) ?_
  · exact Eventually.of_forall fun i => pnorm_meas ((hg i).sub hf) (zero_lt_one.trans_le hp)
  · filter_upwards [hb] with i hi
    filter_upwards [hi,hF] with y hy hy'
    exact (pnorm_sub hp (fun ω => B i (y,ω)) (fun ω => F (y,ω))).trans (add_le_add hy hy')
  · filter_upwards [hb] with i hi
    exact avg_pnorm_sub (hg i) hf hp (avg_integrable (hg i) hp hM hi) h

end BJ2026
