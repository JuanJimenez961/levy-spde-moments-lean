module

public import BJ2026.Dalang
public import BJ2026.PhysicalResolvent

/-!
# The integrable frequency majorant for (6.7) at every positive Laplace parameter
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

variable {A : ℝ → Space d → ℝ≥0∞}

theorem Dalang.shift (hd : Dalang h) {q : ℝ} (hq : 0 < q) :
    (∫⁻ u, greenWeight q u * symbolDensity h u) ≠ ∞ := by
  let m := min q 1
  have hm : 0 < m := lt_min hq zero_lt_one
  have hf := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hf hd.finite) ?_
  rw [← lintegral_const_mul' _ _ hf]
  refine lintegral_mono fun u => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hl : m * (1 + angular u ^ 2) ≤ q + angular u ^ 2 := by
    rw [mul_add,mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))
  have he := ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hl)
  rw [ENNReal.ofReal_mul hm.le,ENNReal.mul_inv (by left; positivity)
    (by left; finiteness)] at he
  exact he

variable [IsSFiniteKernel G]

theorem Dalang.resolvent_finite (hd : Dalang h) (hg : HeatSymbol G ∨ WaveSymbol G)
    (hβ : 0 < β) : laplace dt β (fun t => spectralPower (G t) h) ≠ ∞ := by
  rw [spectralPower_laplace G hd.meas]
  rcases hg with hg | hg
  · simp_rw [hg.laplace hβ]
    exact hd.shift hβ
  · simp_rw [hg.laplace hβ,mul_assoc]
    have hf := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (by positivity : 0 < 2*β)).ne'
    rw [lintegral_const_mul' _ _ hf]
    exact ENNReal.mul_ne_top hf (hd.shift (by positivity))

theorem Dalang.cost (hd : Dalang h) (hh : HeatSymbol G ∨ WaveSymbol G)
    (a : SpectralPair κ h) (br : ∀ t, 0 < t → RapidMeasure (G t))
    (hn : ∀ v, 0 ≤ κ v) (hβ : 0 < β) : laplace dt β (kPower G κ 2) ≠ ∞ := by
  refine Eq.trans_ne (lintegral_congr_ae ?_) (hd.resolvent_finite hh hβ)
  filter_upwards [show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
  rw [kPower_spectral (br t ht) a hn]

def phaseWeight (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (β : ℝ)
    (z : FreqVariables d) :=
  expo (-β) z.1 * freqWeight (G z.1) h z.2.1 z.2.2

theorem phaseWeight_meas (hh : Measurable h) :
    Measurable (phaseWeight G h β) :=
  ((expo_meas _).comp measurable_fst).mul
    (freqWeight_meas hh measurable_fst measurable_snd.fst measurable_snd.snd)

theorem phaseWeight_finite (a : SpectralPair κ h) (br : ∀ t, 0 < t → RapidMeasure (G t))
    (hc : laplace dt β (kPower G κ 2) ≠ ∞) (τ : Measure (Space d)) [IsFiniteMeasure τ] :
    (∫⁻ z, phaseWeight G h β z ∂dt.prod (τ.prod volume)) ≠ ∞ := by
  rw [lintegral_prod _ (phaseWeight_meas a.symbol.1).aemeasurable]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (measure_ne_top τ univ)) ?_
  rw [laplace,← lintegral_mul_const' _ _ (measure_ne_top τ univ)]
  apply lintegral_mono_ae
  filter_upwards [show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
  have hm : Measurable (fun p : Space d × Space d => freqWeight (G t) h p.1 p.2) :=
    freqWeight_meas a.symbol.1 measurable_const measurable_fst measurable_snd
  simp only [phaseWeight]
  rw [lintegral_const_mul _ hm,lintegral_prod _ hm.aemeasurable,mul_assoc,← lintegral_const]
  exact mul_le_mul_right (lintegral_mono (freqWeight_le (br t ht) a)) _

def resolventWeight (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (β : ℝ)
    (p : Space d × Space d) :=
  resolvent G β (p.2+p.1) * symbolDensity h p.2

theorem resolventWeight_meas (hh : Measurable h) :
    Measurable (resolventWeight G h β) :=
  ((resolvent_meas G β).comp (measurable_snd.add measurable_fst)).mul
    ((symbolDensity_meas hh).comp measurable_snd)

theorem resolventWeight_finite (a : SpectralPair κ h) (br : ∀ t, 0 < t → RapidMeasure (G t))
    (hc : laplace dt β (kPower G κ 2) ≠ ∞) (τ : Measure (Space d)) [IsFiniteMeasure τ] :
    (∫⁻ p, resolventWeight G h β p ∂τ.prod volume) ≠ ∞ := by
  have he := phaseWeight_finite a br hc τ
  rw [lintegral_prod_symm _ (phaseWeight_meas a.symbol.1).aemeasurable] at he
  refine Eq.trans_ne (lintegral_congr ?_) he
  exact fun p => (laplace_freqWeight G h β p.1 p.2).symm

theorem phaseWeight_integral (p : Space d × Space d) (hm : Measurable (fun t =>
    phaseWeight G h β (t,p))) (r : Space d) :
    (∫ t, phase r (p.2+p.1) * ((phaseWeight G h β (t,p)).toReal : ℂ) ∂dt) =
      phase r (p.2+p.1) * ((resolventWeight G h β p).toReal : ℂ) := by
  rw [integral_const_mul,integral_complex_ofReal,
    integral_toReal hm.aemeasurable (ae_of_all _ fun t => lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (expo_fin _ _) (ENNReal.rpow_ne_top_of_nonneg
        zero_lt_two.le eNorm_ne_top))),resolventWeight,← laplace_freqWeight]
  rfl

end BJ2026
