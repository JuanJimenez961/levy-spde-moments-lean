module

public import BJ2026.SpatialTransform
public import BJ2026.TestCovariance
public import BJ2026.SpacetimeTest

/-!
# The space-time isometry for complex spectral white noise and colored spatial tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : ST d → ℝ} {u v : ST d → ℂ} {X Y : Ω → ℝ} {Z W : Ω → ℂ}
open FourierTransform SchwartzMap
open scoped Topology ContDiff
variable {a b : ST d → ℂ} {κ k : Space d → ℝ} {h : Space d → ℂ}
  {F : ℝ → Space d → ℂ}

def FrequencyIntegral (ξ : Noise d P) (a : ST d → ℂ) (Z : Ω → ℂ) :=
  ∃ u, Measurable u ∧ ComplexWhiteTest ξ u Z ∧ SpatialTransform u a

theorem frequencyIntegral_exists (hw : ξ.White) (hm : Measurable a) (ha : MemLp a 2 (base d)) :
    ∃ Z, FrequencyIntegral ξ a Z := by
  obtain ⟨u,hu,hi,hf⟩ := spatial_inverse hm ha
  obtain ⟨Z,hZ⟩ := complexWhiteTest_exists hw hu hi
  exact ⟨Z,_,hu,hZ,hf⟩

theorem FrequencyIntegral.unique (hz : FrequencyIntegral ξ a Z)
    (hw : FrequencyIntegral ξ b W) (he : a =ᵐ[base d] b) : Z =ᵐ[P] W := by
  obtain ⟨u,hu,hz,hf⟩ := hz
  obtain ⟨v,hv,hw,hg⟩ := hw
  exact hz.unique hw (hf.unique hg hu hv he)

theorem FrequencyIntegral.pair (hz : FrequencyIntegral ξ a Z)
    (hw : FrequencyIntegral ξ b W) (hξ : ξ.White) :
    (∫ o, Z o * conj (W o) ∂P) = (ξ.variance.toReal : ℂ) *
      ∫ t, ∫ x, a (t,x) * conj (b (t,x)) ∂volume ∂dt := by
  obtain ⟨u,hu,hz,hf⟩ := hz
  obtain ⟨v,hv,hw,hg⟩ := hw
  rw [hz.pair hw hξ,hf.pair hg hu hv hz.mem hw.mem]

def spaceFT (u : ST d → ℂ) (z : ST d) := 𝓕 (fun y => u (z.1,y)) z.2

theorem spaceFT_meas (hu : Measurable u) : Measurable (spaceFT u) := by
  have h : Measurable (fun p : ST d × Space d => phase p.2 p.1.2 * u (p.1.1,p.2)) :=
    (phase_continuous.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).mul
      (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  unfold spaceFT
  simp only [Real.fourier_eq,Circle.smul_def,smul_eq_mul]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def weightedFreq (h : Space d → ℂ) (a : ST d → ℂ) (z : ST d) := a z * h z.2

theorem sectionTransform (A : SpectralPair κ h) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    SpatialTransform (sectionConv κ u) (weightedFreq h (spaceFT u)) := by
  refine ae_of_all _ fun t => ?_
  obtain ⟨φ,hφ⟩ := slice_schwartz hs hc t
  have ht := A.test φ
  rw [fourier_coe,hφ] at ht
  exact ht

theorem section_pair (A : A1 κ h k) (hu : ContDiff ℝ ∞ u) (iu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (iv : HasCompactSupport v) :
    (∫ z, sectionConv κ u z * conj (sectionConv κ v z) ∂base d) =
      ∫ t, ∫ x, spaceFT u (t,x) * conj (spaceFT v (t,x)) ∂spectralLaw h ∂dt := by
  rw [(sectionTransform A.a hu iu).pair (sectionTransform A.a hv iv)
    (sectionConv_meas A.a.kernel.1 hu.continuous.measurable)
    (sectionConv_meas A.a.kernel.1 hv.continuous.measurable)
    (spacetimeTest A hu iu).1 (spacetimeTest A hv iv).1]
  exact integral_congr_ae (ae_of_all _ fun t => spectralLaw_pair A.a.symbol.1
    (fun x => spaceFT u (t,x)) (fun x => spaceFT v (t,x)))

theorem colored_space_time (hw : ξ.White) (A : A1 κ h k)
    (hu : ContDiff ℝ ∞ u) (iu : HasCompactSupport u) :
    ∃ Z, ComplexWhiteTest ξ (sectionConv κ u) Z ∧
      FrequencyIntegral ξ (weightedFreq h (spaceFT u)) Z := by
  have hm := sectionConv_meas A.a.kernel.1 hu.continuous.measurable
  obtain ⟨Z,hZ⟩ := complexWhiteTest_exists hw hm (spacetimeTest A hu iu).1
  exact ⟨Z,hZ,_,hm,hZ,sectionTransform A.a hu iu⟩

theorem colored_test_pair (hw : ξ.White) (hm : Measurable h)
    (hz : FrequencyIntegral ξ (weightedFreq h a) Z)
    (hw' : FrequencyIntegral ξ (weightedFreq h b) W) :
    (∫ o, Z o * conj (W o) ∂P) = (ξ.variance.toReal : ℂ) *
      ∫ t, ∫ x, a (t,x) * conj (b (t,x)) ∂spectralLaw h ∂dt := by
  rw [hz.pair hw' hw]
  exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun t =>
    spectralLaw_pair hm (fun x => a (t,x)) (fun x => b (t,x))))

theorem colored_test_isometry (hw : ξ.White) (hm : Measurable h)
    (hz : FrequencyIntegral ξ (weightedFreq h a) Z) :
    (∫ o, ‖Z o‖^2 ∂P) = ξ.variance.toReal *
      ∫ t, ∫ x, ‖a (t,x)‖^2 ∂spectralLaw h ∂dt := by
  have e := colored_test_pair hw hm hz hz
  have H (t : ℝ) := complex_norm_pair (spectralLaw h) (fun x => a (t,x))
  simp only [complex_norm_pair,H,integral_complex_ofReal,← Complex.ofReal_mul] at e
  exact Complex.ofReal_injective e

end BJ2026
