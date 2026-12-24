module

public import BJ2026.ComplexPair
public import BJ2026.SpatialRepresentative

/-!
# Complex spatial white noise and its Fourier representation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g κ : Space d → ℝ} {u v h : Space d → ℂ} {X Y : ℝ≥0 → Ω → ℝ}
  {Z W : ℝ≥0 → Ω → ℂ} {φ ψ : 𝓢(Space d,ℂ)}

structure ComplexTestIntegral (ξ : Noise d P) (u : Space d → ℂ) (Z : ℝ≥0 → Ω → ℂ) :
    Prop where
  re : TestIntegral ξ (fun y => (u y).re) (fun t ω => (Z t ω).re)
  im : TestIntegral ξ (fun y => (u y).im) (fun t ω => (Z t ω).im)

theorem complexTestIntegral_exists (hw : ξ.White) (hm : Measurable u) (hu : MemLp u 2) :
    ∃ Z, ComplexTestIntegral ξ u Z := by
  obtain ⟨X,hX⟩ := testIntegral_exists hw (Complex.continuous_re.measurable.comp hm) hu.re
  obtain ⟨Y,hY⟩ := testIntegral_exists hw (Complex.continuous_im.measurable.comp hm) hu.im
  exact ⟨fun t ω => ⟨X t ω,Y t ω⟩,hX,hY⟩

theorem ComplexTestIntegral.unique (hz : ComplexTestIntegral ξ u Z)
    (hw : ComplexTestIntegral ξ v W) (he : u =ᵐ[volume] v) (t : ℝ≥0) : Z t =ᵐ[P] W t := by
  filter_upwards [hz.re.unique hw.re (he.mono fun _ h => congrArg Complex.re h) t,
    hz.im.unique hw.im (he.mono fun _ h => congrArg Complex.im h) t] with ω hr hi
  exact Complex.ext hr hi

theorem ComplexTestIntegral.mem (hz : ComplexTestIntegral ξ u Z) : MemLp u 2 :=
  memLp_from_parts hz.re.mem hz.im.mem

theorem ComplexTestIntegral.square (hz : ComplexTestIntegral ξ u Z) (hw : ξ.White) (t : ℝ≥0) :
    MemLp (Z t) 2 P := memLp_from_parts (hz.re.square hw t) (hz.im.square hw t)

theorem ComplexTestIntegral.centered (hz : ComplexTestIntegral ξ u Z) (hw : ξ.White) (t : ℝ≥0) :
    (∫ ω, Z t ω ∂P) = 0 := by
  have := ξ.isProbability
  have hi := (hz.square hw t).integrable (by norm_num)
  exact Complex.ext ((integral_re hi).symm.trans (hz.re.centered hw t))
    ((integral_im hi).symm.trans (hz.im.centered hw t))

theorem ComplexTestIntegral.pair (hz : ComplexTestIntegral ξ u Z)
    (hw : ComplexTestIntegral ξ v W) (hξ : ξ.White) (t s : ℝ≥0) :
    (∫ ω, Z t ω * conj (W s ω) ∂P) =
      ↑(ξ.variance.toReal * min (t:ℝ) (s:ℝ)) * ∫ x, u x * conj (v x) :=
  complex_pair hz.mem hw.mem (hz.square hξ t) (hw.square hξ s) (hz.re.pair hw.re hξ t s)
    (hz.re.pair hw.im hξ t s) (hz.im.pair hw.re hξ t s) (hz.im.pair hw.im hξ t s)

def ComplexSpectralProcess (ξ : Noise d P) (u : Space d → ℂ) (Z : ℝ≥0 → Ω → ℂ) :=
  ∃ v, ComplexTestIntegral ξ v Z ∧ WeakTransform v u

theorem complexSpectralProcess_exists (hw : ξ.White) (hu : MemLp u 2) :
    ∃ Z, ComplexSpectralProcess ξ u Z := by
  let w := (𝓕⁻ (hu.toLp _) : L2Space d)
  have ht : WeakTransform w u := by
    have h := WeakTransform.fromLp (𝓕⁻ (hu.toLp _))
    rw [fourier_fourierInv_eq] at h
    exact h.congr EventuallyEq.rfl hu.coeFn_toLp
  obtain ⟨Z,hZ⟩ := complexTestIntegral_exists hw (Lp.stronglyMeasurable w).measurable (Lp.memLp w)
  exact ⟨Z,_,hZ,ht⟩

theorem ComplexSpectralProcess.unique (hz : ComplexSpectralProcess ξ u Z)
    (hw : ComplexSpectralProcess ξ v W) (he : u =ᵐ[volume] v) (t : ℝ≥0) : Z t =ᵐ[P] W t := by
  obtain ⟨a,ha,h₁⟩ := hz
  obtain ⟨b,hb,h₂⟩ := hw
  exact ha.unique hb (h₁.unique_left h₂ he) t

theorem ComplexSpectralProcess.pair (hz : ComplexSpectralProcess ξ u Z)
    (hw : ComplexSpectralProcess ξ v W) (hξ : ξ.White) (t s : ℝ≥0) :
    (∫ ω, Z t ω * conj (W s ω) ∂P) =
      ↑(ξ.variance.toReal * min (t:ℝ) (s:ℝ)) * ∫ x, u x * conj (v x) := by
  obtain ⟨a,ha,h₁⟩ := hz
  obtain ⟨b,hb,h₂⟩ := hw
  rw [ha.pair hb hξ,h₂.inner h₁ hb.mem ha.mem]

theorem spectralLaw_pair (hm : Measurable h) (u v : Space d → ℂ) :
    (∫ x, u x * h x * conj (v x * h x)) =
      ∫ x, u x * conj (v x) ∂spectralLaw h := by
  rw [spectralLaw_integral hm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul,Complex.ofReal_pow,← Complex.mul_conj']
  ring

theorem complex_colored_exists (hw : ξ.White) (A : A1 κ h f) (φ : 𝓢(Space d,ℂ)) :
    ∃ Z, ComplexTestIntegral ξ (cConv volume φ (complexify κ)) Z ∧
      ComplexSpectralProcess ξ (fun x => 𝓕 φ x * h x) Z := by
  obtain ⟨hi,_,_⟩ := schwartzConvolution A.a A.b φ
  obtain ⟨Z,hZ⟩ := complexTestIntegral_exists hw
    (cConv_meas φ.continuous.measurable A.a.kernel.ofReal.1) hi
  exact ⟨Z,hZ,_,hZ,A.a.test φ⟩

theorem colored_spectral_pair (hw : ξ.White) (A : A1 κ h f)
    (hz : ComplexSpectralProcess ξ (fun x => 𝓕 φ x * h x) Z)
    (hw' : ComplexSpectralProcess ξ (fun x => 𝓕 ψ x * h x) W) (t s : ℝ≥0) :
    (∫ ω, Z t ω * conj (W s ω) ∂P) =
      ↑(ξ.variance.toReal * min (t:ℝ) (s:ℝ)) *
        ∫ x, 𝓕 φ x * conj (𝓕 ψ x) ∂spectralLaw h := by
  rw [hz.pair hw' hw,spectralLaw_pair A.a.symbol.1]

theorem colored_spectral_isometry (hw : ξ.White) (A : A1 κ h f)
    (hz : ComplexSpectralProcess ξ (fun x => 𝓕 φ x * h x) Z) (t : ℝ≥0) :
    (∫ ω, ‖Z t ω‖^2 ∂P) =
      ξ.variance.toReal * t * ∫ x, ‖𝓕 φ x‖^2 ∂spectralLaw h := by
  have e := colored_spectral_pair hw A hz hz t t
  rw [min_self,complex_norm_pair,complex_norm_pair,← Complex.ofReal_mul] at e
  exact Complex.ofReal_injective e

end BJ2026
