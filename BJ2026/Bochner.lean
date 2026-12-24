module

public import BJ2026.SpectrumLimit

/-!
# Existence of the spectral measure under Hypothesis A

We use compact windows and Lévy's tightness criterion. No assumption of
continuity of the random field or of the covariance is required.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
    {g : Space d → ℝ} {τ μ : Measure (Space d)}

open scoped Topology
variable [IsFiniteMeasure P] {b : Space d → ℝ}

theorem Stationary.at_zero (a : Stationary P Z g) : ContinuousAt g 0 := by
  obtain ⟨b,hb⟩ := taper_exists d
  let _ := a.taper_finite hb
  have hc := Complex.continuous_re.comp (characters_continuous (windowSpectrum P Z b))
  apply (hc.continuousAt.div hb.overlap_cont.continuousAt hb.pos.ne').congr
  filter_upwards [hb.overlap_cont.continuousAt.eventually_ne hb.pos.ne'] with r hr
  simp only [Function.comp_apply,Pi.div_apply,characters,a.taper_transform hb,Complex.ofReal_re]
  exact mul_div_cancel_left₀ _ hr

theorem Stationary.normalized (a : Stationary P Z g) (hg : 0 < g 0)
    (hb : Taper b) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ProbabilityMeasure (Space d), ∀ r,
      characters ρ r = ((overlap b (ε • r) / overlap b 0 * (g r / g 0) : ℝ) : ℂ) := by
  let u := fun y => b (ε • y)
  have hu : Taper u := hb.dilate he
  let _ := a.taper_finite hu
  obtain ⟨ρ,hρ⟩ := probability_normalize (windowSpectrum P Z u) (mul_pos hu.pos hg)
    (a.taper_transform hu 0)
  refine ⟨ρ,fun r => ?_⟩
  rw [hρ,characters,a.taper_transform hu,← Complex.ofReal_div]
  congr 1
  unfold u
  rw [overlap_dilate b he,overlap_dilate b he,smul_zero]
  have h0 := hb.pos
  field_simp

omit [IsFiniteMeasure P] in
theorem Stationary.zero_spectrum (a : Stationary P Z g) (hg : g 0 = 0) : Spectrum g 0 := by
  intro r
  have he : Z r =ᵐ[P] 0 :=
    (moment_eq_zero_iff (by norm_num : (0:ℝ) < 2)
      (a.sq r).aestronglyMeasurable.aemeasurable).mp (by rw [a.moment,hg];simp)
  have hr : g r = 0 := by
    simpa [a.eq] using (integral_congr_ae (μ := P) (f := fun ω => Z r ω * Z 0 ω)
      (g := fun _ => (0:ℝ)) (he.mono fun ω h => by simp [h]))
  simp [hr]

theorem Stationary.spectrum (a : Stationary P Z g) :
    ∃ τ : Measure (Space d), IsFiniteMeasure τ ∧ Spectrum g τ := by
  rcases a.nonneg.eq_or_lt with hg|hg
  · exact ⟨0,inferInstance,a.zero_spectrum hg.symm⟩
  obtain ⟨b,hb⟩ := taper_exists d
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  choose ν hν using fun n => a.normalized hg hb (he n)
  let f := fun r => ((g r / g 0 : ℝ) : ℂ)
  have hc : ContinuousAt f 0 :=
    Complex.continuous_ofReal.continuousAt.comp (a.at_zero.div_const _)
  have ht (r) : Tendsto (fun n => characters (ν n) r) atTop (𝓝 (f r)) := by
    have hd : Tendsto (fun n => ε n • r) atTop (𝓝 0) := by
      simpa only [zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const r
    have hh := ((hb.overlap_cont.continuousAt.tendsto.comp hd).div_const (overlap b 0)).mul_const
      (g r / g 0)
    simpa only [hν,f,Function.comp_apply,div_self hb.pos.ne',one_mul] using hh.ofReal
  obtain ⟨ρ,hρ⟩ := spectral_limit ν hc ht
  let τ := ENNReal.ofReal (g 0) • (ρ : Measure (Space d))
  have hf : IsFiniteMeasure τ := by
    constructor
    simp [τ]
  refine ⟨τ,hf,fun r => ?_⟩
  change characters (ENNReal.ofReal (g 0) • (ρ : Measure (Space d))) r = _
  rw [characters_smul _ hg.le,hρ]
  simp only [f,← Complex.ofReal_mul,mul_div_cancel₀ _ hg.ne']

theorem Stationary.continuous (a : Stationary P Z g) : Continuous g := by
  obtain ⟨_,_,h⟩ := a.spectrum
  exact h.continuous

end BJ2026
