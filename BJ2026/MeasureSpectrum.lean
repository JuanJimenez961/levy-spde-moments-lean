module

public import BJ2026.Twisted

/-!
# Spectral isometry for deterministic spatial measures

Time windows are encoded in S. This proves the equality and the sharp
second-moment envelope for every choice of a representing measure.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {S : Kernel ℝ (Space d)}
    {h : Space d → ℂ} {g : ℝ → Space d → ℝ} {τ : ℝ → Measure (Space d)}

def timeSlice (Z : LevyIntegration.Field d Ω) (s : ℝ) (y : Space d) (ω : Ω) := Z ((s,y),ω)

/-- Hypothesis A for fields extended by zero outside the time interval. -/
def HypothesisA (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (g : ℝ → Space d → ℝ) :=
  ∀ᵐ s ∂dt, Stationary P (timeSlice Z s) (g s)

def covarianceAtZero (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (s : ℝ) :=
  moment P 2 (timeSlice Z s 0)

theorem covarianceAtZero_meas [SFinite P] (hz : Measurable Z) :
    Measurable (covarianceAtZero P Z) :=
  ((hz.comp ((measurable_fst.prodMk measurable_const).prodMk
    measurable_snd)).eNorm.pow_const (2:ℝ)).lintegral_prod_right'

theorem HypothesisA.envelope (a : HypothesisA P Z g) :
    Envelope P 2 Z (fun s => covarianceAtZero P Z s ^ (1/2:ℝ)) := by
  filter_upwards [a] with s hs
  intro y
  change moment P 2 (timeSlice Z s y) ≤ (moment P 2 (timeSlice Z s 0) ^ (1/2:ℝ)) ^ (2:ℝ)
  rw [← ENNReal.rpow_mul,hs.moment,hs.moment]
  norm_num

def sliceEnergy (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (s : ℝ) :=
  ∫⁻ ω, moment volume 2 (fun w => timeSlice Z s w ω) ∂P

theorem sliceEnergy_meas [SFinite P] (hz : Measurable Z) :
    Measurable (sliceEnergy P Z) := by
  have hm : Measurable (fun p : (ℝ × Ω) × Space d => ‖Z ((p.1.1,p.2),p.1.2)‖ₑ ^ (2:ℝ)) :=
    (hz.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).eNorm.pow_const _
  exact hm.lintegral_prod_right'.lintegral_prod_right'

theorem fieldEnergy_time [SFinite P] (hz : Measurable Z) :
    fieldEnergy Z P = ∫⁻ s, sliceEnergy P Z s ∂dt := by
  have hm : Measurable (fun p : (ℝ × Ω) × Space d => ‖Z ((p.1.1,p.2),p.1.2)‖ₑ ^ (2:ℝ)) :=
    (hz.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).eNorm.pow_const _
  have hswap : (∫⁻ s, sliceEnergy P Z s ∂dt) =
      ∫⁻ ω, ∫⁻ s, moment volume 2 (fun w => timeSlice Z s w ω) ∂dt ∂P :=
    lintegral_lintegral_swap (f := fun s ω => moment volume 2 (fun w => timeSlice Z s w ω))
      hm.lintegral_prod_right'.aemeasurable
  rw [hswap]
  refine lintegral_congr fun ω => ?_
  exact lintegral_prod _ ((hz.comp measurable_prodMk_right).eNorm.pow_const _).aemeasurable

variable [IsSFiniteKernel S]

theorem spectral_total (b : ∀ᵐ s ∂dt, RapidMeasure (S s)) (hk : SpectralPair κ h)
    (hp : ∀ x, 0 ≤ κ x) :
    totalKernel S κ 2 = ∫⁻ s, spectralPower (S s) h ∂dt := by
  apply lintegral_congr_ae
  filter_upwards [b] with s hs
  exact kPower_spectral hs hk hp

theorem lift_spectral [IsFiniteMeasure P] (hz : Measurable Z)
    (a : HypothesisA P Z g) (b : ∀ᵐ s ∂dt, RapidMeasure (S s))
    (c : ∀ᵐ s ∂dt, IsFiniteMeasure (τ s) ∧ Spectrum (g s) (τ s)) (hk : SpectralPair κ h) :
    AEMeasurable (fun s => twistedPower (S s) h (τ s)) dt ∧
    fieldEnergy (lift S κ Z) P = ∫⁻ s, twistedPower (S s) h (τ s) ∂dt := by
  have hm : Measurable (lift S κ Z) :=
    ((liftIntegrand_meas hk.kernel.1 hz).stronglyMeasurable.integral_kernel_prod_right'
      (κ := S.comap (fun z : ST d × Ω => z.1.1) measurable_fst.fst)).measurable
  have e : sliceEnergy P (lift S κ Z) =ᵐ[dt] fun s => twistedPower (S s) h (τ s) := by
    filter_upwards [a,b,c] with s hs hb hc
    let _ := hc.1
    exact twisted_isometry hs hb hc.2 hk
  exact ⟨(sliceEnergy_meas hm).aemeasurable.congr e,
    (fieldEnergy_time hm).trans (lintegral_congr_ae e)⟩

theorem measureIntegralSpectral (hw : ξ.White) (hz : ξ.Predictable Z)
    (a : HypothesisA P Z g) (b : ∀ᵐ s ∂dt, RapidMeasure (S s))
    (c : ∀ᵐ s ∂dt, IsFiniteMeasure (τ s) ∧ Spectrum (g s) (τ s))
    (hk : SpectralPair κ h) (hp : ∀ x, 0 ≤ κ x)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hu : ∀ᵐ s ∂dt, covarianceAtZero P Z s ≤ C)
    (he : (∫⁻ s, spectralPower (S s) h ∂dt) ≠ ∞) :
    LiftDomain ξ S κ Z ∧ ∃ I : Ω → ℝ, Measurable I ∧ ξ.IsIntegral (lift S κ Z) I ∧
      (∫ ω, I ω ∂P) = 0 ∧
      moment P 2 I = markMoment ξ.ν 2 * ∫⁻ s, twistedPower (S s) h (τ s) ∂dt ∧
      moment P 2 I ≤ markMoment ξ.ν 2 * ∫⁻ s, ENNReal.ofReal (g s 0) * spectralPower (S s) h ∂dt := by
  let _ := ξ.isProbability
  let M := fun s => covarianceAtZero P Z s ^ (1/2:ℝ)
  have hm : Measurable M := (covarianceAtZero_meas hz.measurable).pow_const _
  have hle : ∀ᵐ s ∂dt, M s ≤ C ^ (1/2:ℝ) :=
    hu.mono fun _ hs => ENNReal.rpow_le_rpow hs (by norm_num)
  rw [← spectral_total b hk hp] at he
  obtain ⟨hd,I,hi,hI,_,h0,hi',hi''⟩ := measureIntegral hw hk.kernel.1 hz hm a.envelope
    (weighted_finite (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) hle (by norm_num) he)
  rw [(lift_spectral hz.measurable a b c hk).2] at hi'
  refine ⟨hd,I,hi,hI,h0,hi',hi''.trans_eq (congrArg (markMoment ξ.ν 2 * ·) ?_)⟩
  apply lintegral_congr_ae
  filter_upwards [a,b] with s ha hb
  rw [← ENNReal.rpow_mul,kPower_spectral hb hk hp]
  unfold covarianceAtZero
  rw [ha.moment]
  norm_num

end BJ2026
