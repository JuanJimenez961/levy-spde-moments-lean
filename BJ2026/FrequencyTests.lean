module

public import BJ2026.HermitianSpace

/-!
# Separation by Fourier transforms of bounded spatial sets
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {I : Type*} [mI : MeasurableSpace I] {ν : Measure I} {μ : Measure (Space d)}
    {U V : Lp ℂ 2 (ν.prod μ)} {F : I × Space d → ℂ}

open Metric
variable {D : Set (Space d)} {x u : Space d} {g : Space d → ℂ}

theorem spectral_char_zero (hm : Measurable h)
    (hi : Integrable g (spectralLaw h)) (hz : ∀ x, massFT (spectralLaw h) g x = 0) :
    g =ᵐ[spectralLaw h] 0 := by
  have ht (u) : symbolDensity h u < ∞ := by rw [density_ennreal]; exact ENNReal.ofReal_lt_top
  let G := fun u => (symbolDensity h u).toReal • g u
  have hG : Integrable G :=
    (integrable_withDensity_iff_integrable_smul' (symbolDensity_meas hm) (ae_of_all _ ht)).mp hi
  have he : 𝓕 G = 𝓕 (0 : Space d → ℂ) := by
    rw [← massFT_volume,← massFT_volume]
    funext x
    rw [show massFT volume (0 : Space d → ℂ) x = 0 by simp [massFT],← hz x]
    rw [massFT,massFT,spectralLaw,integral_withDensity_eq_integral_toReal_smul
      (symbolDensity_meas hm) (ae_of_all _ ht)]
    simp only [G,mul_smul_comm]
  have hh := (ft_weak hG).unique_left (ft_weak (integrable_zero _ _ _)) (EventuallyEq.of_eq he)
  rw [spectralLaw,EventuallyEq,ae_withDensity_iff (symbolDensity_meas hm)]
  filter_upwards [hh] with u hu hn
  exact (smul_eq_zero.mp hu).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hn,(ht _).ne⟩)

def indicatorFT (D : Set (Space d)) := measureFT (volume.restrict D)

theorem indicatorFT_eq (hd : MeasurableSet D) :
    indicatorFT D = 𝓕 (D.indicator (fun _ => (1:ℂ))) := by
  funext u
  rw [indicatorFT,← massFT_volume,measureFT,massFT,massFT,← integral_indicator hd]
  simp only [indicator_mul_right]

theorem indicatorFT_meas (D : Set (Space d)) : Measurable (indicatorFT D) :=
  massFT_meas measurable_const

theorem indicatorFT_formula (D : Set (Space d)) (u : Space d) :
    indicatorFT D u = ∫ y in D, phase y u := by
  simp only [indicatorFT,measureFT,massFT,mul_one]

theorem indicatorFT_neg (D : Set (Space d)) (u : Space d) :
    indicatorFT D (-u) = conj (indicatorFT D u) := by
  rw [indicatorFT_formula,indicatorFT_formula,← integral_conj]
  simp only [phase_symm _ (-u),phase_neg,phase_symm u]

theorem indicatorFT_translate (hD : D ∈ boundedBorel d) (x : Space d) :
    ∃ E ∈ boundedBorel d, ∀ u, indicatorFT E u = phase x u * indicatorFT D u := by
  let E := (fun y => y-x) ⁻¹' D
  have hm : MeasurableSet E := hD.1.preimage (measurable_id.sub measurable_const)
  have hb : Bornology.IsBounded E := by
    refine (hD.2.isCompact_closure.image (continuous_const.add continuous_id :
      Continuous (fun y => x+y))).isBounded.subset ?_
    exact fun y hy => ⟨y-x,subset_closure hy,add_sub_cancel _ _⟩
  refine ⟨E,⟨hm,hb⟩,fun u => ?_⟩
  rw [indicatorFT_formula,indicatorFT_formula,← integral_indicator hm,← integral_indicator hD.1,
    ← integral_add_left_eq_self _ x,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : x+y ∈ E ↔ y ∈ D := by
    change x + y - x ∈ D ↔ _
    rw [add_sub_cancel_left]
  change E.indicator (fun y => phase y u) (x+y) = phase x u * D.indicator (fun y => phase y u) y
  by_cases hy : y ∈ D
  · rw [indicator_of_mem (he.mpr hy),indicator_of_mem hy,phase_add]
  rw [indicator_of_notMem (mt he.mp hy),indicator_of_notMem hy,mul_zero]

def smallBall (d n : ℕ) := ball (0:Space d) ((n:ℝ)+1)⁻¹

theorem smallBall_bounded (d n : ℕ) : smallBall d n ∈ boundedBorel d :=
  ⟨measurableSet_ball,isBounded_ball⟩

/-- At each fixed frequency the real part of the character is positive
on a sufficiently small ball. No single nonvanishing test is postulated. -/
theorem indicatorFT_separates (u : Space d) : ∃ n, indicatorFT (smallBall d n) u ≠ 0 := by
  have hc : Continuous fun x => (phase x u).re :=
    Complex.continuous_re.comp (phase_continuous.comp (continuous_id.prodMk continuous_const))
  have he : ∀ᶠ x in 𝓝 (0:Space d), 0 < (phase x u).re :=
    hc.continuousAt.eventually (lt_mem_nhds (by simp [phase]))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hn
  let D := smallBall d n
  have hh (x) (hx : x ∈ D) : 0 < (phase x u).re := hb (ball_subset_ball hn.le hx)
  have hd : 0 < volume D := measure_ball_pos _ _ (by positivity)
  have hF : IsFiniteMeasure (volume.restrict D) := (rapid_restrict (smallBall_bounded d n).2).finite
  have hi : Integrable (fun x => phase x u) (volume.restrict D) :=
    Integrable.of_bound (phase_meas₂ measurable_id measurable_const).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (phase_norm _ _).le)
  have hp : 0 < ∫ x in D, (phase x u).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem (smallBall_bounded d n).1).mono fun x hx => (hh x hx).le) hi.re]
    exact hd.trans_le (measure_mono fun x hx => ⟨(hh x hx).ne',hx⟩)
  have hre : (∫ x in D, (phase x u).re) = (∫ x in D, phase x u).re := integral_re hi
  refine ⟨n,fun h => ?_⟩
  rw [indicatorFT_formula] at h
  rw [hre,h] at hp
  exact (lt_irrefl (0:ℝ)) hp

theorem spatial_tests_total (hm : Measurable h)
    (hi : ∀ D ∈ boundedBorel d, Integrable (fun u => indicatorFT D u * g u) (spectralLaw h))
    (hz : ∀ D ∈ boundedBorel d, (∫ u, indicatorFT D u * g u ∂spectralLaw h) = 0) :
    g =ᵐ[spectralLaw h] 0 := by
  have hd (D) (hD : D ∈ boundedBorel d) :
      (fun u => indicatorFT D u * g u) =ᵐ[spectralLaw h] 0 := by
    refine spectral_char_zero hm (hi D hD) fun x => ?_
    obtain ⟨E,hE,he⟩ := indicatorFT_translate hD x
    simp only [massFT,phase_symm _ x,← mul_assoc,← he,hz E hE]
  filter_upwards [ae_all_iff.mpr (fun n => hd _ (smallBall_bounded d n))] with u hu
  obtain ⟨n,hn⟩ := indicatorFT_separates u
  exact (mul_eq_zero.mp (hu n)).resolve_left hn

theorem time_average_zero [SFinite ν] (hm : Measurable h)
    (hi : ∀ D ∈ boundedBorel d, Integrable (fun z => indicatorFT D z.2 * F z)
      (ν.prod (spectralLaw h)))
    (hz : ∀ D ∈ boundedBorel d, (∫ z, indicatorFT D z.2 * F z ∂ν.prod (spectralLaw h)) = 0) :
    (fun u => ∫ i, F (i,u) ∂ν) =ᵐ[spectralLaw h] 0 := by
  refine spatial_tests_total hm (fun D hD => ?_) (fun D hD => ?_)
  · simpa only [integral_const_mul] using (hi D hD).integral_prod_right
  · have e := hz D hD
    rw [integral_prod_symm _ (hi D hD)] at e
    simpa only [integral_const_mul] using e

end BJ2026
