module

public import BJ2026.SpaceTimeTestSpectrum

/-!
# The deterministic spectral completion in Section 2
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology ContDiff
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {μ : Measure (Space d)} {U V : Lp ℂ 2 μ}
    {Φ : ST d → ℂ}

variable {Y : Lp ℂ 2 (dt.prod μ)}

namespace RealTestST

def plus (φ ψ : RealTestST d) : RealTestST d where
  val := φ.val + ψ.val
  smooth := φ.smooth.add ψ.smooth
  compact := φ.compact.add ψ.compact
  real z := by simp [φ.real,ψ.real]

def scale (r : ℝ) (φ : RealTestST d) : RealTestST d where
  val z := (r:ℂ) * φ.val z
  smooth := contDiff_const.mul φ.smooth
  compact := φ.compact.comp_left (g := fun z => (r:ℂ) * z) (mul_zero _)
  real z := by simp [φ.real]

theorem transform_plus (φ ψ : RealTestST d) :
    spaceFT (φ.plus ψ).val = spaceFT φ.val + spaceFT ψ.val := by
  funext z
  obtain ⟨u,hu⟩ := slice_schwartz φ.smooth φ.compact z.1
  obtain ⟨v,hv⟩ := slice_schwartz ψ.smooth ψ.compact z.1
  have he : (fun y => (φ.plus ψ).val (z.1,y)) = ⇑(u+v) := by
    funext y
    simp [plus,hu,hv]
  rw [Pi.add_apply,spaceFT,spaceFT,spaceFT,he,← hu,← hv,← fourier_coe,← fourier_coe,
    ← fourier_coe,FourierAdd.fourier_add]
  rfl

theorem transform_scale (r : ℝ) (φ : RealTestST d) :
    spaceFT (scale r φ).val = r • spaceFT φ.val := by
  funext z
  obtain ⟨u,hu⟩ := slice_schwartz φ.smooth φ.compact z.1
  have he : (fun y => (scale r φ).val (z.1,y)) = ⇑((r:ℂ) • u) := by
    funext y
    simp [scale,hu]
  rw [Pi.smul_apply,spaceFT,spaceFT,he,← hu,← fourier_coe,← fourier_coe,
    fourier_smul,Complex.real_smul]
  rfl

theorem spectrum_plus (A : A1 κ h f) (φ ψ : RealTestST d) :
    testSpectrum A (φ.plus ψ) = testSpectrum A φ + testSpectrum A ψ := by
  apply Lp.ext
  refine (testSpectrum_ae A _).trans ?_
  rw [transform_plus]
  exact ((testSpectrum_ae A φ).add (testSpectrum_ae A ψ)).symm.trans (Lp.coeFn_add _ _).symm

theorem spectrum_scale (A : A1 κ h f) (r : ℝ) (φ : RealTestST d) :
    testSpectrum A (scale r φ) = r • testSpectrum A φ := by
  apply Lp.ext
  refine (testSpectrum_ae A _).trans ?_
  rw [transform_scale]
  filter_upwards [testSpectrum_ae A φ,Lp.coeFn_smul r (testSpectrum A φ)] with z hz he
  rw [he,Pi.smul_apply,Pi.smul_apply,hz]

end RealTestST

def testRange (A : A1 κ h f) : Submodule ℝ (Lp ℂ 2 (dt.prod (spectralLaw h))) where
  carrier := range (testSpectrum A)
  zero_mem' := by
    let φ : RealTestST d := ⟨0,contDiff_const,HasCompactSupport.zero,by simp⟩
    exact ⟨φ.scale 0,by rw [RealTestST.spectrum_scale,zero_smul]⟩
  add_mem' := by
    rintro _ _ ⟨φ,rfl⟩ ⟨ψ,rfl⟩
    exact ⟨φ.plus ψ,RealTestST.spectrum_plus _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨φ,rfl⟩
    exact ⟨φ.scale r,RealTestST.spectrum_scale _ _ _⟩

/-- The L² quotient includes spectral null sets. No condition on a representative
on those sets enters the conclusion. -/
theorem deterministic_test_completion (A : A1 κ h f) (Y : Lp ℂ 2 (dt.prod (spectralLaw h))) :
    Y ∈ closure (range (testSpectrum A)) ↔ HermitianRep dt (spectralLaw h) Y := by
  let _ := A.neg_spectral
  let _ := spectralLaw_tempered A
  constructor
  · intro hy
    rw [hermitian_iff]
    exact closure_minimal (t := {v | flipFrequency dt (spectralLaw h) v =
      conjugateFrequency dt (spectralLaw h) v})
      (by rintro _ ⟨φ,rfl⟩; exact (hermitian_iff _).mp (testSpectrum_hermitian A φ))
      (isClosed_eq (flipFrequency _ _).continuous (conjugateFrequency _ _).continuous) hy
  · intro hy
    have ht : Submodule.span ℝ (range (smoothProduct (spectralLaw h))) ≤ testRange A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact ⟨productST p,productST_spectrum A p⟩
    exact closure_mono (show (Submodule.span ℝ (range (smoothProduct (spectralLaw h))) :
      Set _) ⊆ range (testSpectrum A) from ht) ((smoothProduct_completion Y).mpr hy)

end BJ2026
