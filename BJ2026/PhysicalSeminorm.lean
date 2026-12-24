module

public import BJ2026.WeightedSections
public import BJ2026.WeightedIntegral

/-!
# The physical seminorm on signed integrands and its bilinear form
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}


variable [SFinite P]

theorem Plus.sections (a : Plus P (spaceVolume d) κ H) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂dt, (∫⁻ w, positiveConv κ volume (fun y => ‖weightSection H r ω y‖ₑ)
      w ^ (2:ℝ)) ≠ ∞ := by
  filter_upwards [a.space_ae] with ω hω
  filter_upwards [hω] with r hr
  simpa only [positiveConv,weightSection,liftMass,liftIntegrand,spaceVolume,Kernel.const_apply,
    eNorm_mul] using hr

theorem Plus.section_cross (a : Plus P (spaceVolume d) κ H)
    (b : Plus P (spaceVolume d) κ J) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂dt, spatialPlus κ volume volume
      (weightSection H r ω) (weightSection J r ω) ≠ ∞ := by
  filter_upwards [a.sections,b.sections] with ω hω hω'
  filter_upwards [hω,hω'] with r hr hr'
  have hm := (weightSection_meas a.meas r ω).eNorm
  have hn := (weightSection_meas b.meas r ω).eNorm
  rw [spatialPlus,← auto_pair a.kernel hm hn]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hr)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hr'))
    (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
      (positiveConv_meas volume a.kernel hm).aemeasurable
      (positiveConv_meas volume a.kernel hn).aemeasurable)

/-- The bilinear form on real predictable fields before multiplication
by the variance of the marks. -/
def physicalPair (P : Measure Ω) (f : Space d → ℝ) (H J : LevyIntegration.Field d Ω) :=
  ∫ ω, ∫ s, ∫ y, ∫ z, H ((s,y),ω) * J ((s,z),ω) * f (y-z) ∂volume ∂volume ∂dt ∂P

theorem Plus.inner_physical (a : Plus P (spaceVolume d) κ H)
    (b : Plus P (spaceVolume d) κ J) (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) :
    ⟪a.vec,b.vec⟫ = physicalPair P f H J := by
  let F := lift (spaceVolume d) κ H * lift (spaceVolume d) κ J
  have hi : Integrable F ((base d).prod P) := a.memLp.integrable_mul b.memLp
  rw [a.inner]
  have e : (∫ z, lift (spaceVolume d) κ H z * b.vec z ∂(base d).prod P) =
      ∫ z, F z ∂(base d).prod P := by
    refine integral_congr_ae ?_
    filter_upwards [b.memLp.coeFn_toLp] with z hz
    exact congrArg (_ * ·) hz
  rw [e,integral_prod_symm _ hi,physicalPair]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae,a.section_cross b] with ω hω h'
  rw [base,integral_prod _ hω]
  apply integral_congr_ae
  filter_upwards [h'] with s hs
  have h₁ := weightSection_meas a.meas s ω
  have h₂ := weightSection_meas b.meas s ω
  refine (signed_pair a.kernel hn h₁ h₂ hs).2.2.trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae ?_)
  filter_upwards [(volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae
    (A.autocorrelation hn)] with z hz
  rw [hz,ENNReal.toReal_ofReal (A.pos _)]
  rfl

theorem Plus.physical_energy (a : Plus P (spaceVolume d) κ H) (A : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) :
    ‖a.vec‖^2 = physicalPair P f H H ∧
    fieldEnergy (color κ H) P = ENNReal.ofReal (physicalPair P f H H) ∧
    fieldEnergy (color κ H) P ≤ plusEnergy P (spaceVolume d) κ H := by
  have e : ‖a.vec‖^2 = physicalPair P f H H :=
    (real_inner_self_eq_norm_sq a.vec).symm.trans (a.inner_physical a A hn)
  have hm : Measurable (color κ H) := lift_meas (spaceVolume d) a.kernel a.meas
  have hi : MemLp (color κ H) 2 ((base d).prod P) := a.memLp
  have hh : ‖a.vec‖^2 = (fieldEnergy (color κ H) P).toReal := by
    rw [fieldEnergy_prod hm]
    exact norm_toLp_sq hi
  refine ⟨e,?_,?_⟩
  · rw [← e,hh,ENNReal.ofReal_toReal ((fieldEnergy_ne_top_iff hm).mpr hi)]
  · rw [fieldEnergy_prod hm,plusEnergy_eq (spaceVolume d) a.kernel a.meas]
    exact lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)

omit [SFinite P] in
theorem physical_isometry {I : Ω → ℝ} (hx : ξ.ColoredIntegral κ H I)
    (a : Plus P (spaceVolume d) κ H) (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) :
    moment P 2 I = markMoment ξ.ν 2 * ENNReal.ofReal (physicalPair P f H H) ∧
    moment P 2 I ≤ markMoment ξ.ν 2 * plusEnergy P (spaceVolume d) κ H := by
  let _ := ξ.isProbability
  have h : moment P 2 I = markMoment ξ.ν 2 * fieldEnergy (color κ H) P :=
    hx.white.energy_eq hx.domain.transformed hx.domain.energy hx.value
  obtain ⟨_,he,hb⟩ := a.physical_energy A hn
  rw [h]
  exact ⟨congrArg _ he,mul_le_mul_right hb _⟩

omit [SFinite P] in
theorem weighted_physical_isometry (b : CellDomain ξ κ Z) (hw : ξ.White)
    (hz : ξ.Predictable Z) (hh : ξ.Predictable H)
    (a : Plus P (spaceVolume d) κ (H*Z)) (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (t : ℝ≥0) :
    moment P 2 (b.integralAt hw hz t (b.ofPlus hh a)) =
      markMoment ξ.ν 2 * ENNReal.ofReal
        (physicalPair P f (upTo t (H*Z)) (upTo t (H*Z))) :=
  (physical_isometry (b.integralAt_ofPlus hw hz hh a t) (a.time t) A hn).1

end BJ2026
