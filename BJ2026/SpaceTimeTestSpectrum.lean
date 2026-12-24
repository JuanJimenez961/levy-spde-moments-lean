module

public import BJ2026.HermitianTensor
public import BJ2026.ReciprocalBound

/-!
# Spatial Fourier transforms of smooth real space-time tests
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

theorem weightedFreq_meas (hh : Measurable h) (hm : Measurable Φ) :
    Measurable (weightedFreq h Φ) := hm.mul (hh.comp measurable_snd)

theorem weightedFreq_power (hh : Measurable h) (hm : Measurable Φ) :
    power2 (base d) (weightedFreq h Φ) = power2 (dt.prod (spectralLaw h)) Φ := by
  rw [spatial_square (weightedFreq_meas hh hm)]
  refine Eq.trans ?_ (lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable).symm
  exact lintegral_congr fun s => spectral_product_energy hh (hm.comp measurable_prodMk_left)

theorem weightedFreq_mem (hh : Measurable h) (hm : Measurable Φ) :
    MemLp (weightedFreq h Φ) 2 (base d) ↔ MemLp Φ 2 (dt.prod (spectralLaw h)) := by
  rw [← power2_finite (weightedFreq_meas hh hm).aestronglyMeasurable,
    ← power2_finite hm.aestronglyMeasurable,weightedFreq_power hh hm]

theorem spaceFT_mem (A : A1 κ h f) (hs : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    MemLp (spaceFT Φ) 2 (dt.prod (spectralLaw h)) := by
  have hh := A.a.symbol.1
  have hm := spaceFT_meas hs.continuous.measurable
  exact (weightedFreq_mem hh hm).mp (((sectionTransform A.a hs hc).memLp
    (sectionConv_meas A.a.kernel.1 hs.continuous.measurable) (weightedFreq_meas hh hm)).mp
      (spacetimeTest A hs hc).1)

structure RealTestST (d : ℕ) where
  val : ST d → ℂ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  real : ∀ z, conj (val z) = val z

def testSpectrum (A : A1 κ h f) (φ : RealTestST d) :=
  (spaceFT_mem A φ.smooth φ.compact).toLp _

theorem testSpectrum_ae (A : A1 κ h f) (φ : RealTestST d) :
    ⇑(testSpectrum A φ) =ᵐ[dt.prod (spectralLaw h)] spaceFT φ.val :=
  (spaceFT_mem A φ.smooth φ.compact).coeFn_toLp

theorem testSpectrum_hermitian (A : A1 κ h f) (φ : RealTestST d) :
    HermitianRep dt (spectralLaw h) (testSpectrum A φ) := by
  let _ := A.neg_spectral
  refine HermitianRep.congr ?_ (testSpectrum_ae A φ).symm
  refine ae_of_all _ fun z => ?_
  obtain ⟨v,he⟩ := slice_schwartz φ.smooth φ.compact z.1
  have hr : ∀ x, conj (v x) = v x := by rw [he]; exact fun x => φ.real _
  have e := real_schwartz_hermitian hr z.2
  rw [fourier_coe,he] at e
  exact e

def productST (p : SmoothTime × RealSpaceTest d) : RealTestST d where
  val z := (p.1.val z.1:ℂ) * p.2.val.val z.2
  smooth := ((Complex.ofRealCLM.contDiff.comp (p.1.val.smooth ⊤)).comp contDiff_fst).mul
    ((p.2.val.val.smooth ⊤).comp contDiff_snd)
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact
      (IsCompact.prod (show IsCompact (tsupport ⇑p.1.val) from p.1.property)
        (show IsCompact (tsupport ⇑p.2.val.val) from p.2.val.property)) fun z hz => ?_
    exact ⟨subset_tsupport _ (fun e => hz (by simp [e])),
      subset_tsupport _ (fun e => hz (by simp [e]))⟩
  real z := by rw [map_mul,Complex.conj_ofReal,p.2.property]

theorem productST_transform (p : SmoothTime × RealSpaceTest d) (z : ST d) :
    spaceFT (productST p).val z = (p.1.val z.1:ℂ) * 𝓕 p.2.val.val z.2 := by
  have he : (fun x => (productST p).val (z.1,x)) =
      ⇑((p.1.val z.1:ℂ) • p.2.val.val : 𝓢(Space d,ℂ)) := by
    funext x
    simp [productST]
  rw [spaceFT,he]
  rw [← fourier_coe,fourier_smul]
  rfl

theorem productST_spectrum (A : A1 κ h f) (p : SmoothTime × RealSpaceTest d) :
    let _ := spectralLaw_tempered A
    testSpectrum A (productST p) = smoothProduct (spectralLaw h) p := by
  let _ := spectralLaw_tempered A
  apply Lp.ext
  filter_upwards [testSpectrum_ae A (productST p),complexTensor_ae (timeTestLp p.1)
    (realSpaceVector (spectralLaw h) p.2),Measure.quasiMeasurePreserving_fst.ae
      (timeTestLp_ae p.1),Measure.quasiMeasurePreserving_snd.ae
      (spaceTestLp_ae (μ := spectralLaw h) p.2.val)] with z he hz ha hv
  exact he.trans ((productST_transform _ _).trans
    ((congrArg₂ (· * ·) (congrArg Complex.ofReal ha.symm) hv.symm).trans hz.symm))

end BJ2026
