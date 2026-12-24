module

public import BJ2026.BracketIntegral

/-!
# The physical covariance of the weighted spatial tests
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

def weightSection (Z : LevyIntegration.Field d Ω) (a : ℝ) (ω : Ω) (y : Space d) :=
  Z ((a,y),ω)

theorem weightSection_meas (hz : Measurable Z) (a : ℝ) (ω : Ω) :
    Measurable (weightSection Z a ω) :=
  hz.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

theorem Plus.space_ae [SFinite P] (a : Plus P (spaceVolume d) κ H) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂dt, (∫⁻ w, liftMass (spaceVolume d) κ H ((r,w),ω) ^ (2:ℝ)) ≠ ∞ := by
  have hm := (liftMass_meas (spaceVolume d) a.kernel a.meas).pow_const (2:ℝ)
  have hf := a.finite
  rw [lintegral_prod_symm _ hm.aemeasurable] at hf
  filter_upwards [ae_lt_top hm.lintegral_prod_left' hf] with ω hω
  have hg : Measurable (fun z => liftMass (spaceVolume d) κ H (z,ω) ^ (2:ℝ)) := hm.comp (measurable_prodMk_right (y := ω))
  change (∫⁻ z, liftMass (spaceVolume d) κ H (z,ω) ^ (2:ℝ) ∂dt.prod volume) < ∞ at hω
  rw [lintegral_prod _ hg.aemeasurable] at hω
  exact (ae_lt_top hg.lintegral_prod_right' hω.ne).mono fun _ h => h.ne

theorem NoiseSet.section_ae (D : NoiseSet d) (b : CellDomain ξ κ Z) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂dt, (∫⁻ w, positiveConv κ (volume.restrict D.region)
      (fun y => ‖weightSection Z r ω y‖ₑ) w ^ (2:ℝ)) ≠ ∞ := by
  let _ := ξ.isProbability
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => (D.weight_plus b n).space_ae)] with ω hω
  filter_upwards [ae_all_iff.mpr hω,show ∀ᵐ r ∂dt, 0 < r from ae_restrict_mem measurableSet_Ioi]
    with r hr hp
  obtain ⟨n,hn⟩ := exists_nat_ge r
  have hle : r ≤ ((n:ℝ≥0):ℝ) := by simpa using hn
  have e (w : Space d) :
      liftMass (spaceVolume d) κ (upTo n (D.weight Z)) ((r,w),ω) =
        positiveConv κ (volume.restrict D.region) (fun y => ‖weightSection Z r ω y‖ₑ) w := by
    rw [D.weight_mass]
    simp only [liftIntegrand,upTo,indicator,mem_ofPred_eq,hp,hle,and_self,↓reduceIte,
      eNorm_mul,positiveConv,weightSection]
  simp_rw [← e]
  exact hr n

theorem weighted_section_pair (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z)
    (hk : Measurable κ) (D E : NoiseSet d) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂dt, spatialPlus κ (volume.restrict D.region)
      (volume.restrict E.region) (weightSection Z r ω) (weightSection Z r ω) ≠ ∞ := by
  filter_upwards [D.section_ae b,E.section_ae b] with ω hD hE
  filter_upwards [hD,hE] with r h₁ h₂
  have hm := (weightSection_meas hz.measurable r ω).eNorm
  have hp (U : NoiseSet d) := (positiveConv_meas (volume.restrict U.region) hk hm).aemeasurable
    (μ := volume)
  rw [spatialPlus,← auto_pair hk hm hm]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) h₁)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) h₂))
    (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two (hp D) (hp E))

def sectionCovariance (D E : NoiseSet d) (f : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (r : ℝ) (ω : Ω) :=
  ∫ y in D.region, ∫ z in E.region, Z ((r,y),ω) * Z ((r,z),ω) * f (y-z)

theorem weighted_covariance_ae (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z)
    (a : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂dt,
      (∫ w, color κ (D.weight Z) ((r,w),ω) * color κ (E.weight Z) ((r,w),ω)) =
        sectionCovariance D E f Z r ω := by
  filter_upwards [weighted_section_pair b hz a.a.kernel.1 D E] with ω hω
  filter_upwards [hω] with r hr
  have hm := weightSection_meas hz.measurable r ω
  have he := (signed_pair a.a.kernel.1 hn hm hm hr).2.2
  simp_rw [D.color_weight,E.color_weight]
  refine he.trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae ((volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae
    (a.autocorrelation hn))] with z hz
  rw [hz,ENNReal.toReal_ofReal (a.pos _)]
  rfl

end BJ2026
