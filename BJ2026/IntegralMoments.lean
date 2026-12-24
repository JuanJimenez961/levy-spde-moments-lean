module

public import BJ2026.MeasureIntegral

/-!
# Theorems 3.3 and 3.4

First use Minkowski on the white-noise energy. Then apply weighted
Jensen to recover the finite-interval form with the same constant.
We work with a measurable envelope M, as in the notes.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z H : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {S : Kernel ℝ (Space d)}
    {p q : ℝ} {M : ℝ → ℝ≥0∞} {I : Ω → ℝ}

theorem moment_mono_power [IsProbabilityMeasure P] (hI : Measurable I)
    (hq : 0 < q) (hp : q ≤ p) {c : ℝ≥0∞} (h : moment P p I ≤ c^p) :
    moment P q I ≤ c^q := by
  have ht : 0 < p/q := div_pos (hq.trans_le hp) hq
  have hh := jensen_power P (hI.eNorm.pow_const q) ((one_le_div hq).mpr hp)
  simp only [measure_univ,ENNReal.one_rpow,one_mul,← ENNReal.rpow_mul,
    mul_div_cancel₀ _ hq.ne'] at hh
  apply (ENNReal.rpow_le_rpow_iff ht).mp
  rw [← ENNReal.rpow_mul,mul_div_cancel₀ _ hq.ne']
  exact hh.trans h

theorem Envelope.lower [IsProbabilityMeasure P] (hz : Measurable Z)
    (hM : Envelope P p Z M) (hq : 0 < q) (hp : q ≤ p) : Envelope P q Z M := by
  filter_upwards [hM] with s hs
  intro y
  exact moment_mono_power (hz.comp measurable_prodMk_left) hq hp (hs y)

/-- The Minkowski step in the probability variable, before specializing
the pointwise envelope to a spatial convolution. -/
theorem whiteCost_bound [IsProbabilityMeasure P] (hh : Measurable H) (hp : 2 ≤ p)
    {g : ST d → ℝ≥0∞} (hg : ∀ᵐ z ∂base d, moment P p (fun ω => H (z,ω)) ≤ g z ^ p) :
    whiteCost P H p ≤ (∫⁻ z, g z ^ (2:ℝ) ∂base d) ^ (p/2) +
      ∫⁻ z, g z ^ p ∂base d := by
  have hpos : 0 < p := by linarith
  have he : 2 * (p / 2) = p := by ring
  have ht : p * (p/2)⁻¹ = 2 := by field_simp
  let F (a : Ω × ST d) := ‖H (a.2,a.1)‖ₑ ^ (2:ℝ)
  have hm : Measurable F := (hh.comp measurable_swap).eNorm.pow_const _
  apply add_le_add
  · refine (minkowski_power (P := P) (μ := base d) (by linarith : 1 ≤ p/2) hm).trans
      (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity))
    filter_upwards [hg] with z hz
    simp only [F,← ENNReal.rpow_mul,he]
    exact (ENNReal.rpow_le_rpow hz (by positivity : 0 ≤ (p/2)⁻¹)).trans_eq
      (by rw [← ENNReal.rpow_mul,ht])
  · have he' : (∫⁻ ω, moment (base d) p (fun z => H (z,ω)) ∂P) =
        ∫⁻ z, moment P p (fun ω => H (z,ω)) ∂base d :=
      lintegral_lintegral_swap (f := fun ω z => ‖H (z,ω)‖ₑ ^ p)
        ((hh.comp measurable_swap).eNorm.pow_const _).aemeasurable
    exact he'.le.trans (lintegral_mono_ae hg)

variable [IsSFiniteKernel S]

/-- Theorem 3.4. The terminal integral is the white representation from
Theorem 3.2. Neither the constant nor the proof depends on a horizon. -/
theorem momentIntegral (hw : ξ.White) (hp : 2 ≤ p) (hk : Measurable κ)
    (hz : ξ.Predictable Z) (hm : Measurable M) (hM : Envelope P p Z M)
    (he : weighted S κ M 2 ≠ ∞) (hi : ξ.IsIntegral (lift S κ Z) I) :
    moment P p I ≤ rosConstant ξ.ν p *
      (weighted S κ M 2 ^ (p/2) + weighted S κ M p) := by
  let _ := ξ.isProbability
  have h₂ := Envelope.lower hz.measurable hM (by norm_num : (0:ℝ) < 2) hp
  have h := liftDomain_of_envelope hk hz hm h₂ he
  rw [weighted_eq S hk hm (by norm_num),weighted_eq S hk hm (by linarith : 0 ≤ p)]
  refine (poissonRosenthal hw hp h.predictable h.energy hi).trans
    (mul_le_mul_right (whiteCost_bound h.predictable.measurable hp ?_) _)
  exact lift_moment S hk hz.measurable (by linarith) hM

theorem jensen_energy (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hm : Measurable M) (hp : 2 ≤ p) :
    weighted S κ M 2 ^ (p/2) ≤ totalKernel S κ 2 ^ (p/2-1) *
      ∫⁻ s, M s ^ p * kPower S κ 2 s ∂dt := by
  have hf := kPower_meas S hk 2
  have h := jensen_power (dt.withDensity (kPower S κ 2))
    (hm.pow_const (2:ℝ)) (by linarith : 1 ≤ p/2)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul dt hf (hm.pow_const (2:ℝ)),
    lintegral_withDensity_eq_lintegral_mul dt hf ((hm.pow_const (2:ℝ)).pow_const (p/2))] at h
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul,show 2*(p/2)=p by ring,
    mul_comm (kPower S κ 2 _) _] at h
  exact h

/-- Theorem 3.3. At p = 2 the maximum is one, including at zero energy. -/
theorem momentOnInterval (hw : ξ.White) (hp : 2 ≤ p) (hk : Measurable κ)
    (hz : ξ.Predictable Z) (hm : Measurable M) (hM : Envelope P p Z M)
    (he : weighted S κ M 2 ≠ ∞) (hi : ξ.IsIntegral (lift S κ Z) I) :
    moment P p I ≤ rosConstant ξ.ν p * max 1 (totalKernel S κ 2 ^ (p/2-1)) *
      ∫⁻ s, M s ^ p * (kPower S κ 2 s + kPower S κ p s) ∂dt := by
  have h := momentIntegral hw hp hk hz hm hM he hi
  rw [mul_assoc]
  refine h.trans (mul_le_mul_right ?_ _)
  simp_rw [mul_add (M _ ^ p)]
  rw [lintegral_add_left (show Measurable (fun s => M s^p * kPower S κ 2 s) from
    (hm.pow_const p).mul (kPower_meas S hk _)),mul_add]
  exact add_le_add ((jensen_energy S hk hm hp).trans (mul_le_mul_left (le_max_right _ _) _))
    (le_mul_of_one_le_left zero_le (le_max_left _ _))

end BJ2026
