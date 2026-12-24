module

public import BJ2026.Cells
public import BJ2026.SpacetimeTest

/-!
# Local finiteness for the elementary colored fields
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {Z H : LevyIntegration.Field d Ω} {κ : Space d → ℝ}
    {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]

open FourierTransform

def SpatialFinite (κ : Space d → ℝ) :=
  ∀ D : Set (Space d), MeasurableSet D → Bornology.IsBounded D →
    (∫⁻ w, (∫⁻ y in D, ‖κ (w-y)‖ₑ) ^ (2:ℝ)) ≠ ∞

theorem rapid_restrict {D : Set (Space d)} (hb : Bornology.IsBounded D) :
    RapidMeasure (volume.restrict D) := by
  refine ⟨measurable_const,fun n => ?_⟩
  simp only [norm_one,mul_one]
  exact ((wt_continuous n).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure

theorem spectral_local {h : Space d → ℂ} (a : SpectralPair κ h)
    (b : tempered (fun ξ => ‖h ξ‖ ^ 2)) (hp : ∀ x, 0 ≤ κ x) :
    SpatialFinite κ := by
  intro D hm hb
  obtain ⟨-,hg,-⟩ := indicatorConvolution a b hp hm hb
  have he : measureFT (volume.restrict D) = 𝓕 (D.indicator (fun _ => (1:ℂ))) := by
    ext1 ξ
    rw [← massFT_volume,measureFT,massFT,massFT,← integral_indicator hm]
    simp only [indicator_mul_right]
  rw [spatial_power (rapid_restrict hb) a hp,spectralPower,he]
  exact (power2_finite hg.aestronglyMeasurable).mpr hg

def boxKernel (D : Set (Space d)) := Kernel.const ℝ (volume.restrict D)

instance boxKernel.finite (D : Set (Space d)) : IsSFiniteKernel (boxKernel D) := by
  unfold boxKernel
  infer_instance

theorem weighted_box {C : ℝ≥0∞} (hC : C ≠ ∞) (T : ℝ) {D : Set (Space d)}
    (hm : MeasurableSet D) (hb : Bornology.IsBounded D) (hf : SpatialFinite κ) :
    weighted (boxKernel D) κ ((Ioc 0 T).indicator (fun _ => C)) 2 ≠ ∞ := by
  let K := ∫⁻ w, (∫⁻ y in D, ‖κ (w-y)‖ₑ) ^ (2:ℝ)
  have he : weighted (boxKernel D) κ ((Ioc 0 T).indicator (fun _ => C)) 2 =
      ∫⁻ s, (Ioc 0 T).indicator (fun _ => C ^ (2:ℝ) * K) s ∂dt := by
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioc 0 T
    · rw [indicator_of_mem hs,indicator_of_mem hs]
      rfl
    simp [hs]
  rw [he,lintegral_indicator measurableSet_Ioc,setLIntegral_const]
  have ht : dt (Ioc 0 T) ≠ ∞ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (Measure.restrict_le_self _)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) (hf D hm hb)) ht

theorem plus_box [IsProbabilityMeasure P] (hk : Measurable κ) (hf : SpatialFinite κ)
    (hz : Measurable Z) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C))
    {B : Set (ST d × Ω)} (hm : MeasurableSet B) {D : Set (Space d)}
    (hd : MeasurableSet D) (hb : Bornology.IsBounded D)
    {T : ℝ} (hw : ∀ z ∈ B, z.1.2 ∈ D ∧ z.1.1 ≤ T) :
    Plus P (spaceVolume d) κ (B.indicator Z) := by
  have hu := hz.indicator hm
  have hM : Envelope P 2 (B.indicator Z) ((Ioc 0 T).indicator (fun _ => C)) := by
    filter_upwards [he,show ∀ᵐ s ∂dt, 0 < s from ae_restrict_mem measurableSet_Ioi] with s hs hpos
    intro y
    by_cases ht : s ≤ T
    · rw [indicator_of_mem (show s ∈ Ioc 0 T from ⟨hpos,ht⟩)]
      refine le_trans ?_ (hs y)
      refine lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ (by norm_num : (0:ℝ) ≤ 2)
      by_cases h : ((s,y),ω) ∈ B <;> simp [h]
    · have h0 (ω) : ((s,y),ω) ∉ B := fun h => ht (hw _ h).2
      simp [moment,h0]
  have hm' : Measurable ((Ioc 0 T).indicator (fun _ => C)) :=
    measurable_const.indicator measurableSet_Ioc
  refine ⟨hk,hu,?_⟩
  have hh := ne_top_of_le_ne_top (weighted_box hC T hd hb hf)
    (liftMass_energy (boxKernel D) hk hu hm' hM)
  have eq : liftMass (spaceVolume d) κ (B.indicator Z) =
      liftMass (boxKernel D) κ (B.indicator Z) := by
    funext z
    change (∫⁻ y, ‖liftIntegrand κ (B.indicator Z) z y‖ₑ) =
      ∫⁻ y in D, ‖liftIntegrand κ (B.indicator Z) z y‖ₑ
    rw [← lintegral_indicator hd]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
    have h0 : ((z.1.1,y),z.2) ∉ B := fun h => hy (hw _ h).1
    simp [hy,liftIntegrand,h0]
  rwa [eq]

theorem plus_cell (ξ : Noise d P) (hk : Measurable κ) (hf : SpatialFinite κ)
    (hz : Measurable Z) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C))
    {B : Set (ST d × Ω)} (h : B ∈ cells ξ) :
    Plus P (spaceVolume d) κ (B.indicator Z) := by
  let _ := ξ.isProbability
  have hm := cells_meas ξ _ (MeasurableSpace.measurableSet_generateFrom h)
  obtain ⟨_,⟨A,hA,D,hD,rfl⟩,rfl⟩ := h
  rcases hA with ⟨E,hE,rfl⟩|⟨s,t,E,hE,rfl⟩
  · apply plus_box hk hf hz hC he hm hD.1 hD.2 (T := 0)
    intro z hz
    exact ⟨hz.2,Real.toNNReal_le_iff_le_coe.mp (mem_singleton_iff.mp hz.1.1).le⟩
  · apply plus_box hk hf hz hC he hm hD.1 hD.2 (T := t)
    intro z hz
    exact ⟨hz.2,Real.toNNReal_le_iff_le_coe.mp hz.1.1.2⟩

end BJ2026
