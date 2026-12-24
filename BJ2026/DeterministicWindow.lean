module

public import BJ2026.RealDeterministic
public import BJ2026.TestIncrements
public import BJ2026.CovarianceSets
public import BJ2026.FourierDilation

/-!
# Identification of the fixed-time integral and the integral of a rectangle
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

def SpatialColored (ξ : Noise d P) (h a : Space d → ℂ) (K : ℝ≥0 → Ω → ℝ) :=
  SpectralProcess ξ (fun x => a x * h x) K

theorem spatialColored_exists (hw : ξ.White) (B : SpectralPair κ h)
    (hm : Measurable a) (hi : MemLp a 2 (spectralLaw h))
    (he : ∀ᵐ x ∂spectralLaw h, a (-x) = conj (a x)) :
    ∃ K, SpatialColored ξ h a K := by
  refine spectralProcess_exists hw ?_ (spectral_multiplier_real B he)
  exact (energy_iff (hm.mul B.symbol.1)).mp
    ((spectral_product_energy B.symbol.1 hm).trans_ne
      ((power2_finite hm.aestronglyMeasurable).mpr hi))

theorem SpatialColored.unique (hk : SpatialColored ξ h a K) (hr : SpatialColored ξ h b R)
    (hh : Measurable h) (he : a =ᵐ[spectralLaw h] b) (t : ℝ≥0) :
    K t =ᵐ[P] R t := SpectralProcess.unique hk hr (spectral_multiplier_congr hh he) t

theorem SpatialColored.isometry (hk : SpatialColored ξ h a K) (hw : ξ.White)
    (hh : Measurable h) (t : ℝ≥0) :
    (∫ ω, K t ω ^ 2 ∂P) = ξ.variance.toReal * (t:ℝ) * ∫ x, ‖a x‖^2 ∂spectralLaw h := by
  obtain ⟨g,hg,ht⟩ := hk
  have he := ht.inner ht (complexify_lp.mpr hg.mem) (complexify_lp.mpr hg.mem)
  rw [spectralLaw_pair hh a a,complex_norm_pair,complex_norm_pair] at he
  have hr := Complex.ofReal_injective he
  simp only [complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hr
  rw [← hr]
  simpa only [sq,min_self] using hg.pair hg hw t t

def timeWindowFT (t : ℝ≥0) (a : Space d → ℂ) (z : ST d) :=
  (Ioc 0 (t:ℝ)).indicator (fun _ => a z.2) z.1

theorem SpatialColored.atTime (hk : SpatialColored ξ h a K) (t : ℝ≥0) :
    RealDeterministic ξ h (timeWindowFT t a) (K t) := by
  obtain ⟨g,hg,ht⟩ := hk
  have he := hg.atTimeTest t
  refine ⟨fun z => (intervalTest 0 t g z:ℂ),Complex.continuous_ofReal.measurable.comp he.meas,
    ⟨he,by simpa using he.smul 0⟩,ae_of_all _ fun s => ?_⟩
  by_cases hs : s ∈ Ioc 0 (t:ℝ)
  · simpa only [intervalTest,NNReal.coe_zero,indicator_of_mem hs,weightedFreq,timeWindowFT,
      complexify] using! ht
  · simpa only [intervalTest,NNReal.coe_zero,indicator_of_notMem hs,weightedFreq,timeWindowFT,
      Complex.ofReal_zero,zero_mul] using! ht.mul 0

theorem IsColored.frequency {Z : ColoredFamily d Ω} (hz : IsColored ξ κ Z)
    (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D : NoiseSet d) :
    SpatialColored ξ h (indicatorFT D.region) (Z D) := by
  refine ⟨_,hz.test A.a.kernel.1 (spectral_local A.a A.b hn) D,?_⟩
  obtain ⟨u,v,he⟩ := indicatorConvolution A.a A.b hn D.meas D.bound
  have ht := WeakTransform.fromLp (u.toLp _)
  rw [he] at ht
  have hs := ht.congr u.coeFn_toLp v.coeFn_toLp
  rw [blockColumn_complex,D.block] at hs
  rw [indicatorFT_eq D.meas]
  exact hs

theorem IsColored.rectangle {Z : ColoredFamily d Ω} (hz : IsColored ξ κ Z)
    (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D : NoiseSet d) (t : ℝ≥0) :
    RealDeterministic ξ h (timeWindowFT t (indicatorFT D.region)) (Z D t) :=
  (hz.frequency A hn D).atTime t

end BJ2026
