module

public import BJ2026.Energy

/-!
# Physical transfer for Lemma 3.1

All fields are extended by zero after their terminal time. A finite
plus seminorm implies that the actual spatial convolution defines
a point of the completed colored space and yields one integral process.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {S : Kernel ℝ (Space d)}
    [IsSFiniteKernel S]

theorem liftDomain_of_plus (hk : Measurable κ) (hh : ξ.Predictable H)
    (he : plusEnergy P S κ H ≠ ∞) :
    LiftDomain ξ S κ H ∧ fieldEnergy (lift S κ H) P ≤ plusEnergy P S κ H := by
  let _ := ξ.isProbability
  have hp := lift_predictable S hk hh
  rw [plusEnergy_eq S hk hh.measurable] at he ⊢
  have hE : fieldEnergy (lift S κ H) P ≤
      ∫⁻ z, liftMass S κ H z ^ (2:ℝ) ∂(base d).prod P := by
    rw [fieldEnergy_prod hp.measurable]
    exact lintegral_mono fun z =>
      ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)
  refine ⟨⟨hp,?_,ne_top_of_le_ne_top he hE⟩,hE⟩
  filter_upwards [ae_lt_top ((liftMass_meas S hk hh.measurable).pow_const _) he] with z h
  refine ⟨((liftIntegrand_meas hk hh.measurable).comp measurable_prodMk_left).aestronglyMeasurable,
    (hasFiniteIntegral_def _ _).mpr ?_⟩
  change liftMass S κ H z < ∞
  exact lt_top_iff_ne_top.mpr fun e =>
    h.ne (by rw [e,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 2)])

abbrev spaceVolume (d : ℕ) := Kernel.const ℝ (volume : Measure (Space d))

theorem colorDomain_of_plus (hk : Measurable κ) (hh : ξ.Predictable H)
    (he : plusEnergy P (spaceVolume d) κ H ≠ ∞) :
    ξ.ColorDomain κ H := by
  have h := (liftDomain_of_plus hk hh he).1
  exact ⟨hk,hh,h.absolute,h.energy⟩

theorem local_of_energy (he : fieldEnergy H P ≠ ∞) : LocallySquareIntegrable H P := by
  intro t
  apply ne_top_of_le_ne_top he
  refine lintegral_mono fun ω => lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)
  simp only [upTo,indicator,mem_ofPred_eq]
  split <;> simp

/-- The completion and the transformed white integral coincide at every
deterministic time. The same martingale supplies all these random variables. -/
theorem integralTransfer (hw : ξ.White) (hk : Measurable κ) (hh : ξ.Predictable H)
    (he : plusEnergy P (spaceVolume d) κ H ≠ ∞) :
    fieldEnergy (color κ H) P ≤ plusEnergy P (spaceVolume d) κ H ∧
    ∃ X, ξ.ColoredProcess κ H X ∧ Martingale X ξ.F P ∧ ∀ t,
      ξ.IsIntegral (upTo t (color κ H)) (X t) ∧
      ∃ h : ξ.ColorDomain κ (upTo t H),
        X t =ᵐ[P] (hw.coloredL2 κ h.toColorSpace : Ω → ℝ) := by
  have h := colorDomain_of_plus hk hh he
  have hd : ξ.LocalColorDomain κ H := ⟨hk,hh,h.convolution,local_of_energy h.energy⟩
  obtain ⟨X,hx,hm,_⟩ := hw.colored_process_exists hd
  exact ⟨(liftDomain_of_plus hk hh he).2,X,hx,hm,fun t =>
    ⟨hx.integral t,hd.restrict t,(hx.at_time t).unique (hw.coloredL2_eq (hd.restrict t))⟩⟩

end BJ2026
