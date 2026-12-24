module

public import BJ2026.WeightedTime
public import BJ2026.DeterministicCriterion

/-!
# Theorem 3.2 at all terminal times with one martingale version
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

variable [IsSFiniteKernel S]

theorem Stationary.sup_second (a : Stationary P Y₀ g₀) :
    (⨆ y, BJ2026.moment P 2 (Y₀ y)) = ENNReal.ofReal (g₀ 0) := by
  simp_rw [a.moment]
  exact ciSup_const

/-- One vector of the completion and one predictable integrand suffice
for every terminal time. In particular the isometry uses the convolution
measure itself and the bound takes a spatial supremum. -/
theorem measure_process (hw : ξ.White) (hz : ξ.Predictable Z)
    (a : HypothesisA P Z g) (b : ∀ᵐ s ∂dt, RapidMeasure (S s))
    (A : A1 κ h f) (hp : ∀ x, 0 ≤ κ x)
    (hC : C ≠ ∞) (hu : ∀ᵐ s ∂dt, covarianceAtZero P Z s ≤ C)
    (he : (∫⁻ s, spectralPower (S s) h ∂dt) ≠ ∞) :
    MemLp (detProfile S κ) 2 (base d) ∧ LiftDomain ξ S κ Z ∧
    ∃ (hc : CellDomain ξ κ Z) (hd : Plus P S κ Z) (hv : hd.vec ∈ hc.completion)
      (σ : Kernel ℝ (Space d)) (X : ℝ≥0 → Ω → ℝ),
      (∀ s, IsFiniteMeasure (σ s)) ∧ (∀ᵐ s ∂dt, Spectrum (g s) (σ s)) ∧
      ξ.IsIntegralProcess (lift S κ Z) X ∧ Martingale X ξ.F P ∧
      (∀ ω, IsCadlag fun t => X t ω) ∧
      ∀ t, X t =ᵐ[P] hc.integralAt hw hz t ⟨hd.vec,hv⟩ ∧
      (∫ ω, X t ω ∂P) = 0 ∧
      moment P 2 (X t) = markMoment ξ.ν 2 *
        ∫⁻ s in Ioc 0 (t:ℝ), power2 ((spectralLaw h).conv (σ s)) (measureFT (S s)) ∧
      moment P 2 (X t) ≤ markMoment ξ.ν 2 *
        ∫⁻ s in Ioc 0 (t:ℝ), (⨆ y, moment P 2 (timeSlice Z s y)) * spectralPower (S s) h := by
  let _ := ξ.isProbability
  obtain ⟨hs,hl,⟨hc,hd,hv⟩,σ,hσ,hg,_⟩ :=
    measureRepresentation hw hz a b A.a A.b hp hC hu he
  have hloc := local_of_energy hl.energy
  obtain ⟨X,hX,hm,_,hcad,_⟩ := hw.cadlag_martingale hl.predictable hloc
  refine ⟨detProfile_mem A.a.kernel.1 hp hs,hl,hc,hd,hv,σ,X,hσ,hg,hX,hm,hcad,fun t => ?_⟩
  have hrep := hc.integralAt_rep hw hz ⟨hd.vec,hv⟩ hl.predictable hd.memLp.coeFn_toLp.symm t
  have hc' := hg.mono fun s h => And.intro (hσ s) h
  obtain ⟨heq,hle⟩ := lift_spectral_at hz.measurable a b hc' A.a hp t
  have e : moment P 2 (X t) = markMoment ξ.ν 2 * fieldEnergy (upTo t (lift S κ Z)) P :=
    hw.energy_eq (hl.predictable.upTo t) (hloc t) (hX t)
  refine ⟨tendstoInMeasure_ae_unique (hX t).2 hrep.2,
    hw.mean_zero (hl.predictable.upTo t) (hloc t) (hX t),
    e.trans (congrArg _ heq),e.le.trans (mul_le_mul_right (hle.trans_eq ?_) _)⟩
  have hr : dt.restrict (Ioc 0 (t:ℝ)) = volume.restrict (Ioc 0 (t:ℝ)) := by
    rw [dt,Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  rw [← hr]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae a] with s ha
  rw [ha.sup_second]

end BJ2026
