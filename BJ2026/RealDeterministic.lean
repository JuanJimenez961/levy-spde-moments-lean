module

public import BJ2026.TestCompletion

/-!
# The real integral of an arbitrary Hermitian spectral representative
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {μ : Measure (Space d)} {U V : Lp ℂ 2 μ}
    {Φ : ST d → ℂ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {X Y : Ω → ℝ} {Z : Ω → ℂ} {a b u : Space d → ℂ} {g : Space d → ℝ}
    {F H : ST d → ℂ} {K R : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

theorem spectral_multiplier_congr (hh : Measurable h) (e : a =ᵐ[spectralLaw h] b) :
    (fun x => a x * h x) =ᵐ[volume] (fun x => b x * h x) := by
  rw [spectralLaw,EventuallyEq,ae_withDensity_iff (symbolDensity_meas hh)] at e
  filter_upwards [e] with x hx
  by_cases hc : h x = 0
  · simp [hc]
  rw [hx (by simp [symbolDensity,hc])]

theorem spectral_multiplier_real (B : SpectralPair κ h)
    (e : ∀ᵐ x ∂spectralLaw h, a (-x) = conj (a x)) :
    ∀ᵐ x ∂volume, a (-x) * h (-x) = conj (a x * h x) := by
  rw [spectralLaw,ae_withDensity_iff (symbolDensity_meas B.symbol.1)] at e
  filter_upwards [e,B.hermitian] with x hx hv
  rw [hv,map_mul]
  by_cases hc : h x = 0
  · simp [hc]
  rw [hx (by simp [symbolDensity,hc])]

theorem weightedFreq_congr (hh : Measurable h) (hm : Measurable F) (hn : Measurable H)
    (e : F =ᵐ[dt.prod (spectralLaw h)] H) :
    weightedFreq h F =ᵐ[base d] weightedFreq h H := by
  change weightedFreq h F =ᵐ[dt.prod volume] weightedFreq h H
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (weightedFreq_meas hh hm)
    (weightedFreq_meas hh hn))).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod e] with t ht
  exact spectral_multiplier_congr (a := fun x => F (t,x)) (b := fun x => H (t,x)) hh ht

def RealDeterministic (ξ : Noise d P) (h : Space d → ℂ) (F : ST d → ℂ) (X : Ω → ℝ) :=
  FrequencyIntegral ξ (weightedFreq h F) (fun ω => (X ω:ℂ))

theorem realDeterministic_exists (hw : ξ.White) (B : SpectralPair κ h)
    (hm : Measurable F) (hi : MemLp F 2 (dt.prod (spectralLaw h)))
    (he : HermitianRep dt (spectralLaw h) F) : ∃ X, RealDeterministic ξ h F X := by
  obtain ⟨u,hu,hi,ht⟩ := spatial_inverse (weightedFreq_meas B.symbol.1 hm)
    ((weightedFreq_mem B.symbol.1 hm).mpr hi)
  have hr : ∀ᵐ t ∂dt, ∀ᵐ x ∂volume, (↑(u (t,x)).re : ℂ) = u (t,x) := by
    filter_upwards [ht,spatial_square_ae hu hi,Measure.ae_ae_of_ae_prod he] with t e h₁ h₂
    exact e.real_of_hermitian h₁ (spectral_multiplier_real (a := fun x => F (t,x)) B h₂)
  obtain ⟨X,hX⟩ := whiteTest_exists hw (Complex.continuous_re.measurable.comp hu) hi.re
  have hg := Complex.continuous_ofReal.measurable.comp hX.meas
  have hc : ComplexWhiteTest ξ (fun z => (↑(u z).re : ℂ)) (fun ω => (X ω:ℂ)) := by
    refine ⟨hX,?_⟩
    simpa using hX.smul 0
  refine ⟨X,_,hg,hc,?_⟩
  filter_upwards [ht,hr] with t e r
  exact e.congr (r.mono fun _ g => g.symm) EventuallyEq.rfl

theorem RealDeterministic.unique (hx : RealDeterministic ξ h F X)
    (hy : RealDeterministic ξ h H Y) (hh : Measurable h)
    (hm : Measurable F) (hn : Measurable H) (e : F =ᵐ[dt.prod (spectralLaw h)] H) :
    X =ᵐ[P] Y :=
  (FrequencyIntegral.unique hx hy (weightedFreq_congr hh hm hn e)).mono fun _ hu =>
    Complex.ofReal_injective hu

theorem RealDeterministic.square (hx : RealDeterministic ξ h F X) (hw : ξ.White) :
    MemLp X 2 P := by
  obtain ⟨_,_,hX,_⟩ := hx
  exact hX.re.square hw

theorem RealDeterministic.isometry (hx : RealDeterministic ξ h F X) (hw : ξ.White)
    (hh : Measurable h) (hi : MemLp F 2 (dt.prod (spectralLaw h))) :
    (∫ ω, X ω^2 ∂P) = ξ.variance.toReal *
      ∫ z, ‖F z‖^2 ∂dt.prod (spectralLaw h) := by
  have he := colored_test_isometry hw hh hx
  rw [integral_prod _ ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)]
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using! he

end BJ2026
