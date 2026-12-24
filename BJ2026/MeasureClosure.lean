module

public import BJ2026.SingularSlice

/-!
# Theorem 3.2. Membership in the completion and the isometry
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

variable {g : ℝ → Space d → ℝ} {h : Space d → ℂ}

theorem plus_uniform [IsProbabilityMeasure P] (hk : Measurable κ)
    (hz : Measurable Z) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C))
    (hs : totalKernel S κ 2 ≠ ∞) : Plus P S κ Z :=
  ⟨hk,hz,ne_top_of_le_ne_top
    (weighted_finite hC (ae_of_all _ fun _ => le_rfl) (by norm_num) hs)
    (liftMass_energy S hk hz measurable_const he)⟩

theorem measureDensity (hc : CellDomain ξ κ Z) (a : HypothesisA P Z g)
    (hf : SpatialFinite κ) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C))
    (hs : totalKernel S κ 2 ≠ ∞) (b : Plus P S κ Z) :
    b.vec ∈ hc.completion := by
  let _ := ξ.isProbability
  apply closedSpan_test
  intro Y hy
  have hm := (Lp.stronglyMeasurable Y).measurable
  have hd := dual_zero hc b.kernel hf b.meas hC he hy
  have hp := (measurePreserving_prodAssoc dt (volume : Measure (Space d)) P).symm _
  have hu := (Lp.memLp Y).comp_measurePreserving hp
  have hi := hp.integrable_comp_of_integrable (b.memLp.integrable_mul (Lp.memLp Y))
  have hsq : ∀ᵐ s ∂dt, MemLp (Function.uncurry (timeSlice (Y : LevyIntegration.Field d Ω) s))
      2 (volume.prod P) := by
    filter_upwards [hu.integrable_sq.prod_right_ae] with s h
    have hm' : Measurable (Function.uncurry (timeSlice (Y : LevyIntegration.Field d Ω) s)) :=
      hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).mpr h
  rw [b.inner]
  change (∫ z, (lift S κ Z * (Y : LevyIntegration.Field d Ω)) z ∂(dt.prod volume).prod P) = 0
  rw [← hp.integral_comp']
  refine (integral_prod _ hi).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [hsq,hd,a,ae_lt_top (kPower_meas S b.kernel (p := 2)) hs] with s hy' h0 ha hv
  have hm' : Measurable (Function.uncurry (timeSlice (Y : LevyIntegration.Field d Ω) s)) :=
    hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact singular_slice (μ := S s) ha b.kernel hv.ne hm' hy' h0

/-- The complete statement with S restricted to the time window under consideration. -/
theorem measureRepresentation (hw : ξ.White) (hz : ξ.Predictable Z)
    (a : HypothesisA P Z g) (b : ∀ᵐ s ∂dt, RapidMeasure (S s))
    (hk : SpectralPair κ h) (hm : tempered (fun x => ‖h x‖ ^ 2)) (hp : ∀ x, 0 ≤ κ x)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hu : ∀ᵐ s ∂dt, covarianceAtZero P Z s ≤ C)
    (he : (∫⁻ s, spectralPower (S s) h ∂dt) ≠ ∞) :
    totalKernel S κ 2 ≠ ∞ ∧ LiftDomain ξ S κ Z ∧
    (∃ (hc : CellDomain ξ κ Z) (hd : Plus P S κ Z), hd.vec ∈ hc.completion) ∧
    ∃ τ : Kernel ℝ (Space d), (∀ s, IsFiniteMeasure (τ s)) ∧
      (∀ᵐ s ∂dt, Spectrum (g s) (τ s)) ∧
      ∃ I : Ω → ℝ, Measurable I ∧ ξ.IsIntegral (lift S κ Z) I ∧ (∫ ω, I ω ∂P) = 0 ∧
        moment P 2 I = markMoment ξ.ν 2 * ∫⁻ s, twistedPower (S s) h (τ s) ∂dt ∧
        moment P 2 I ≤ markMoment ξ.ν 2 * ∫⁻ s, ENNReal.ofReal (g s 0) * spectralPower (S s) h ∂dt := by
  let _ := ξ.isProbability
  obtain ⟨hs,hd,ht⟩ := spectralIsometry hw hz a b hk hp hC hu he
  refine ⟨hs,hd,?_,ht⟩
  have h0 := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hC
  have hE : Envelope P 2 Z (fun _ => C ^ (1/2:ℝ)) := by
    filter_upwards [a.envelope,hu] with s h1 h2
    exact fun y => (h1 y).trans (ENNReal.rpow_le_rpow
      (ENNReal.rpow_le_rpow h2 (by norm_num)) (by norm_num))
  have hf := spectral_local hk hm hp
  have hc := cellDomain_of_envelope ξ hk.kernel.1 hf hz.measurable h0 hE
  have hplus := plus_uniform hk.kernel.1 hz.measurable h0 hE hs
  exact ⟨hc,hplus,measureDensity hc a hf h0 hE hs hplus⟩

end BJ2026
