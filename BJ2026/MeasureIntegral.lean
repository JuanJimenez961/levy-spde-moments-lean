module

public import BJ2026.Lift

/-!
# The physical-space part of Theorem 3.2

The spatial integral is defined on representatives, including in the
singular-measure case. Finite weighted energy implies absolute spatial
integrability almost everywhere and membership in the white L² domain.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {S : Kernel ℝ (Space d)}
    {p : ℝ} {M : ℝ → ℝ≥0∞} {I J : Ω → ℝ}

def weighted (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (M : ℝ → ℝ≥0∞)
    (p : ℝ) := ∫⁻ s, M s ^ p * kPower S κ p s ∂dt

def totalKernel (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p : ℝ) :=
  ∫⁻ s, kPower S κ p s ∂dt

theorem weighted_finite {c : ℝ≥0∞} (hc : c ≠ ∞) (hM : ∀ᵐ s ∂dt, M s ≤ c)
    (hp : 0 ≤ p) (hf : totalKernel S κ p ≠ ∞) : weighted S κ M p ≠ ∞ := by
  have hn := ENNReal.rpow_ne_top_of_nonneg hp hc
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hn hf)
  rw [totalKernel,← lintegral_const_mul' _ _ hn]
  apply lintegral_mono_ae
  filter_upwards [hM] with s hs
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hs hp) _

variable [IsSFiniteKernel S]

theorem weighted_eq (S : Kernel ℝ (Space d)) [IsSFiniteKernel S] (hk : Measurable κ)
    (hm : Measurable M) (hp : 0 ≤ p) :
    weighted S κ M p = ∫⁻ z, (M z.1 * profile S κ z)^p ∂base d := by
  have h : Measurable (fun z : ST d => (M z.1 * profile S κ z)^p) :=
    ((hm.comp measurable_fst).mul (profile_meas S hk)).pow_const _
  rw [base,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro s
  have ha : Measurable (fun w => profile S κ (s,w)) :=
    (profile_meas S hk).comp measurable_prodMk_left
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp,kPower]
  rw [lintegral_const_mul _ (ha.pow_const p)]

theorem liftMass_energy [SigmaFinite P] (S : Kernel ℝ (Space d))
    [IsSFiniteKernel S] (hk : Measurable κ) (hz : Measurable Z)
    (hm : Measurable M) (hM : Envelope P 2 Z M) :
    (∫⁻ z, liftMass S κ Z z ^ (2:ℝ) ∂(base d).prod P) ≤ weighted S κ M 2 := by
  rw [weighted_eq S hk hm (by norm_num),
    lintegral_prod _ ((liftMass_meas S hk hz).pow_const _).aemeasurable]
  exact lintegral_mono_ae (liftMass_moment S hk hz (by norm_num) hM)

theorem lift_energy [SigmaFinite P] (S : Kernel ℝ (Space d))
    [IsSFiniteKernel S] (hk : Measurable κ) (hz : Measurable Z)
    (hm : Measurable M) (hM : Envelope P 2 Z M) :
    fieldEnergy (lift S κ Z) P ≤ weighted S κ M 2 := by
  have h : Measurable (lift S κ Z) :=
    ((liftIntegrand_meas hk hz).stronglyMeasurable.integral_kernel_prod_right'
      (κ := S.comap (fun z : ST d × Ω => z.1.1) measurable_fst.fst)).measurable
  rw [fieldEnergy_prod h]
  exact le_trans (lintegral_mono fun z =>
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num : (0:ℝ) ≤ 2))
    (liftMass_energy S hk hz hm hM)

theorem liftDomain_of_envelope (hk : Measurable κ) (hz : ξ.Predictable Z)
    (hm : Measurable M) (hM : Envelope P 2 Z M) (he : weighted S κ M 2 ≠ ∞) :
    LiftDomain ξ S κ Z := by
  let _ := ξ.isProbability
  refine ⟨lift_predictable S hk hz, ?_,ne_top_of_le_ne_top he
    (lift_energy S hk hz.measurable hm hM)⟩
  have hf := ne_top_of_le_ne_top he (liftMass_energy S hk hz.measurable hm hM)
  filter_upwards [ae_lt_top ((liftMass_meas S hk hz.measurable).pow_const _) hf] with z h
  refine ⟨((liftIntegrand_meas hk hz.measurable).comp measurable_prodMk_left).aestronglyMeasurable,
    (hasFiniteIntegral_def _ _).mpr ?_⟩
  change liftMass S κ Z z < ∞
  exact lt_top_iff_ne_top.mpr fun e =>
    h.ne (by rw [e,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 2)])

/-- The predictable representation, exact white isometry and upper
bound of Theorem 3.2. The spectral equality is a separate statement. -/
theorem measureIntegral (hw : ξ.White) (hk : Measurable κ) (hz : ξ.Predictable Z)
    (hm : Measurable M) (hM : Envelope P 2 Z M) (he : weighted S κ M 2 ≠ ∞) :
    LiftDomain ξ S κ Z ∧ ∃ I : Ω → ℝ, Measurable I ∧ ξ.IsIntegral (lift S κ Z) I ∧
      ξ.CompensatedL2 (jump (lift S κ Z)) I ∧ (∫ ω, I ω ∂P) = 0 ∧
      moment P 2 I = markMoment ξ.ν 2 * fieldEnergy (lift S κ Z) P ∧
      moment P 2 I ≤ markMoment ξ.ν 2 * weighted S κ M 2 := by
  let _ := ξ.isProbability
  have h := liftDomain_of_envelope hk hz hm hM he
  obtain ⟨I,hi,hj,hc⟩ := hw.exists_integral h.predictable h.energy
  have H := hw.energy_eq h.predictable h.energy hj
  exact ⟨h,I,hi,hj,hc,hw.mean_zero h.predictable h.energy hj,H,
    H.le.trans (mul_le_mul_right (lift_energy S hk hz.measurable hm hM) _)⟩

/-- Equality at each deterministic point is enough. In particular no
Lebesgue equivalence class is restricted to a sphere in space. -/
theorem lift_congr [IsProbabilityMeasure P] (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : Measurable Z) (hy : Measurable Y)
    (h : ∀ᵐ s ∂dt, ∀ y, (fun ω => Z ((s,y),ω)) =ᵐ[P] fun ω => Y ((s,y),ω)) :
    lift S κ Z =ᵐ[(base d).prod P] lift S κ Y := by
  have hm {U : LevyIntegration.Field d Ω} (hu : Measurable U) : Measurable (lift S κ U) :=
    ((liftIntegrand_meas hk hu).stronglyMeasurable.integral_kernel_prod_right'
      (κ := S.comap (fun z : ST d × Ω => z.1.1) measurable_fst.fst)).measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm hz) (hm hy))).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z he
  have hm' : MeasurableSet {a : Space d × Ω | Z ((z.1,a.1),a.2) = Y ((z.1,a.1),a.2)} :=
    measurableSet_eq_fun (hz.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      (hy.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have ht : ∀ᵐ a ∂(S z.1).prod P, Z ((z.1,a.1),a.2) = Y ((z.1,a.1),a.2) :=
    (Measure.ae_prod_iff_ae_ae hm').mpr (ae_of_all _ he)
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht)] with ω hω
  apply integral_congr_ae
  filter_upwards [hω] with y he'
  exact congrArg (· * κ (z.2-y)) he'

end BJ2026
