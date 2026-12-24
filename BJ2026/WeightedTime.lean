module

public import BJ2026.WeightedIsometry
public import BJ2026.WeightedIntegral
public import BJ2026.MeasureClosure

/-!
# Spectral energies on a time interval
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

variable {S σ : Kernel ℝ (Space d)} {g : ℝ → Space d → ℝ} {Φ : ST d → ℝ}
  {μ τ : Measure (Space d)} {Y₀ : Space d → Ω → ℝ} {g₀ : Space d → ℝ}

theorem CellDomain.weighted_test_isometry (b : CellDomain ξ κ Z)
    (hw : ξ.White) (hz : ξ.Predictable Z) (a : HypothesisA P Z g)
    (hc : ∀ᵐ s ∂dt, IsFiniteMeasure (σ s) ∧ Spectrum (g s) (σ s))
    (hk : SpectralPair κ h) (hm : Measurable Φ)
    (hs : ∀ᵐ s ∂dt, Rapid volume (complexify (fun y => Φ (s,y))))
    (hd : Plus P (spaceVolume d) κ ((Φ ∘ Prod.fst) * Z)) :
    moment P 2 (b.integral hw hz (b.ofPlus (ξ.deterministic_predictable hm) hd)) =
      markMoment ξ.ν 2 * ∫⁻ s, power2 ((spectralLaw h).conv (σ s)) (spatialFT Φ s) ∂dt := by
  let _ := ξ.isProbability
  have hi := b.integral_ofPlus hw hz (ξ.deterministic_predictable hm) hd
  rw [← weighted_spectral_energy a hz.measurable hc hk hm hs]
  exact hw.energy_eq hi.domain.transformed hi.domain.energy hi.value

theorem fieldEnergy_upTo [SFinite P] (hm : Measurable J) (t : ℝ≥0) :
    fieldEnergy (upTo t J) P = ∫⁻ s in Ioc 0 (t:ℝ), sliceEnergy P J s ∂dt := by
  have hu : Measurable (upTo t J) := hm.indicator
    ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_fst.fst measurable_const))
  rw [fieldEnergy_time hu,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases he : 0 < s ∧ s ≤ (t:ℝ)
  · simp [sliceEnergy,timeSlice,upTo,indicator,he]
  · simp only [sliceEnergy,timeSlice,upTo,indicator,mem_ofPred_eq,mem_Ioc,ite_eq_right he]
    simp [moment]

theorem twistedPower_le [IsProbabilityMeasure P] [IsFiniteMeasure τ]
    (a : Stationary P Y₀ g₀) (b : RapidMeasure μ) (c : Spectrum g₀ τ)
    (hk : SpectralPair κ h) (hp : ∀ x, 0 ≤ κ x) :
    twistedPower μ h τ ≤ ENNReal.ofReal (g₀ 0) * spectralPower μ h := by
  let _ := b.finite
  rw [← twisted_isometry a b c hk,← spatial_power b hk hp]
  refine le_trans ?_ (sliceMass_energy (μ := μ) hk.kernel.1 a.meas (fun y => (a.moment y).le))
  rw [lintegral_prod_symm _ ((sliceMass_meas hk.kernel.1 a.meas).pow_const _).aemeasurable]
  exact lintegral_mono fun ω => lintegral_mono fun w =>
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)

variable [IsSFiniteKernel S]

theorem lift_spectral_at [IsProbabilityMeasure P] (hz : Measurable Z)
    (a : HypothesisA P Z g) (b : ∀ᵐ s ∂dt, RapidMeasure (S s))
    (c : ∀ᵐ s ∂dt, IsFiniteMeasure (σ s) ∧ Spectrum (g s) (σ s))
    (hk : SpectralPair κ h) (hp : ∀ x, 0 ≤ κ x) (t : ℝ≥0) :
    fieldEnergy (upTo t (lift S κ Z)) P =
      (∫⁻ s in Ioc 0 (t:ℝ), power2 ((spectralLaw h).conv (σ s)) (measureFT (S s))) ∧
    fieldEnergy (upTo t (lift S κ Z)) P ≤
      ∫⁻ s in Ioc 0 (t:ℝ), ENNReal.ofReal (g s 0) * spectralPower (S s) h := by
  have hr : dt.restrict (Ioc 0 (t:ℝ)) = volume.restrict (Ioc 0 (t:ℝ)) := by
    rw [dt,Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  rw [fieldEnergy_upTo (lift_meas S hk.kernel.1 hz),← hr]
  have hs : ∀ᵐ s ∂dt, sliceEnergy P (lift S κ Z) s =
      power2 ((spectralLaw h).conv (σ s)) (measureFT (S s)) ∧
      sliceEnergy P (lift S κ Z) s ≤ ENNReal.ofReal (g s 0) * spectralPower (S s) h := by
    filter_upwards [a,b,c] with s ha hb hc
    let _ := hc.1
    have hi : sliceEnergy P (lift S κ Z) s = twistedPower (S s) h (σ s) :=
      twisted_isometry ha hb hc.2 hk
    rw [hi]
    exact ⟨twistedPower_conv hk.symbol.1,twistedPower_le ha hb hc.2 hk hp⟩
  exact ⟨lintegral_congr_ae (ae_restrict_of_ae (hs.mono fun _ he => he.1)),
    lintegral_mono_ae (ae_restrict_of_ae (hs.mono fun _ he => he.2))⟩

end BJ2026
