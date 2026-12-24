module

public import BJ2026.Criterion
public import BJ2026.MeasureIntegral

/-!
# Remark 5. The additional term for a deterministic measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {κ : Space d → ℝ} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]
    {p q t T : ℝ} {I : Ω → ℝ}

def detProfile (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (z : ST d) :=
  ∫ y, κ (z.2-y) ∂S z.1

theorem detProfile_meas (S : Kernel ℝ (Space d)) [IsSFiniteKernel S] (hk : Measurable κ) :
    Measurable (detProfile S κ) := by
  have h : Measurable (fun z : ST d × Space d => κ (z.1.2-z.2)) :=
    hk.comp (measurable_fst.snd.sub measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right'
    (κ := S.comap Prod.fst measurable_fst)).measurable

omit [MeasurableSpace Ω] in
theorem lift_one (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) :
    lift S κ (fun _ : ST d × Ω => (1:ℝ)) = deterministic (detProfile S κ) := by
  funext z
  simp only [lift,liftIntegrand,one_mul,detProfile,deterministic]

theorem profile_power (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (p : ℝ) :
    (∫⁻ z, profile S κ z ^ p ∂base d) = totalKernel S κ p := by
  exact lintegral_prod _ ((profile_meas S hk).pow_const _).aemeasurable

theorem detProfile_norm (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (hf : totalKernel S κ 2 ≠ ∞) :
    (fun z => ‖detProfile S κ z‖ₑ) =ᵐ[base d] profile S κ := by
  rw [← profile_power S hk] at hf
  filter_upwards [ae_lt_top ((profile_meas S hk).pow_const _) hf] with z hz
  have hi : Integrable (fun y => κ (z.2-y)) (S z.1) := by
    refine ⟨(hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    change profile S κ z < ∞
    exact lt_top_iff_ne_top.mpr fun he => hz.ne (by rw [he,ENNReal.top_rpow_of_pos zero_lt_two])
  rw [detProfile,Real.eNorm_of_nonneg (integral_nonneg fun _ => hn _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)]
  simp only [profile,Real.eNorm_of_nonneg (hn _)]

theorem detProfile_moment (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (hf : totalKernel S κ 2 ≠ ∞) (p : ℝ) :
    moment (base d) p (detProfile S κ) = totalKernel S κ p := by
  rw [moment,← profile_power S hk]
  exact lintegral_congr_ae ((detProfile_norm hk hn hf).mono fun _ h => congrArg (· ^ p) h)

theorem detProfile_mem (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (hf : totalKernel S κ 2 ≠ ∞) :
    MemLp (detProfile S κ) 2 (base d) := by
  simpa using (moment_finite_iff zero_lt_two (detProfile_meas S hk).aemeasurable).mp
    ((detProfile_moment hk hn hf 2).trans_ne hf)

/-- S is extended by zero outside the time interval. When its energy
vanishes the white integral is zero almost surely. -/
theorem deterministic_zero (hw : ξ.White) (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (hz : totalKernel S κ 2 = 0) (hi : ξ.IsIntegral (lift S κ (fun _ => 1)) I) :
    I =ᵐ[P] 0 := by
  rw [lift_one] at hi
  have hf := hz.trans_ne ENNReal.zero_ne_top
  exact det_integral_zero hw (detProfile_meas S hk) (detProfile_mem hk hn hf) hi
    (.inl ((moment_eq_zero_iff zero_lt_two (detProfile_meas S hk).aemeasurable).mp
    ((detProfile_moment hk hn hf 2).trans hz)))

theorem deterministic_criterion (hw : ξ.White) (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (hf : totalKernel S κ 2 ≠ ∞) (hz : totalKernel S κ 2 ≠ 0) (hv : ξ.ν ≠ 0)
    (hi : ξ.IsIntegral (lift S κ (fun _ => 1)) I) (hp : 2 ≤ p) :
    moment P p I ≠ ∞ ↔ markMoment ξ.ν p ≠ ∞ ∧ totalKernel S κ p ≠ ∞ := by
  let _ := ξ.sigmaFinite
  have hm := detProfile_meas S hk
  have hp' : 0 < p := zero_lt_two.trans_le hp
  rw [lift_one] at hi
  rw [detMomentIff hw hm (detProfile_mem hk hn hf) hi hp,intensity,
    marked_finite_iff ξ.noZero hm hp',← moment_eq_zero_iff zero_lt_two hm.aemeasurable,
    ← moment_finite_iff hp' hm.aemeasurable,detProfile_moment hk hn hf,detProfile_moment hk hn hf,
    or_iff_right hz,or_iff_right hv]

end BJ2026
