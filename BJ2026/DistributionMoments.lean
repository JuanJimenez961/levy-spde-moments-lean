module

public import BJ2026.DistributionProcess
public import BJ2026.ExactMoment

/-!
# Theorems 3.3 and 3.4 for the process of Theorem 3.2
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
open FourierTransform SchwartzMap
open scoped ComplexConjugate
variable {T : ℝ≥0} {U : ℝ → 𝓢'(Space d,ℂ)} {F : ℝ → Space d → ℂ}

variable {p q : ℝ} {M : ℝ≥0∞}

theorem RepresentsOn.finite (b : RepresentsOn U S T) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (he : (∫⁻ r in Ioc 0 (T:ℝ), power2 (spectralLaw h) (F r)) ≠ ∞) :
    totalKernel S κ 2 ≠ ∞ := by
  let _ := b.sfinite
  rw [spectral_total (ae_of_all _ b.rapid) A hn,b.energy a hF A.symbol.1]
  exact he

theorem kPower_column [IsSFiniteKernel S] (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (he : totalKernel S κ 2 ≠ ∞) (p : ℝ) (t : ℝ≥0) :
    kPower S κ p =ᵐ[volume.restrict (Ioc 0 (t:ℝ))] columnPower (detProfile S κ) p := by
  rw [← dt_window]
  apply ae_restrict_of_ae
  have h : (fun z => ‖detProfile S κ z‖ₑ) =ᵐ[dt.prod volume] profile S κ :=
    detProfile_norm hk hn he
  filter_upwards [Measure.ae_ae_of_ae_prod h] with r hr
  exact lintegral_congr_ae (hr.mono fun w hw => congrArg (· ^ p) hw.symm)

theorem spatialSup_inside (P : Measure Ω) (p : ℝ) (Z : LevyIntegration.Field d Ω) (ht : t ≤ T) :
    spatialSup P p (upTo T Z) =ᵐ[volume.restrict (Ioc 0 (t:ℝ))] spatialSup P p Z := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hrT : r ∈ Ioc 0 (T:ℝ) := ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩
  rw [spatialSup,timeSlice_inside hrT]
  rfl

theorem window_power_finite (he : totalKernel S κ 2 ≠ ∞) (t : ℝ≥0) :
    (∫⁻ r in Ioc 0 (t:ℝ), kPower S κ 2 r) ≠ ∞ := by
  rw [← dt_window]
  exact ne_top_of_le_ne_top he (setLIntegral_le_lintegral _ _)

theorem window_column_finite [IsSFiniteKernel S] (hk : Measurable κ) (hn : ∀ x, 0 ≤ κ x)
    (he : totalKernel S κ 2 ≠ ∞)
    (hf : (∫⁻ r in Ioc 0 (T:ℝ), columnPower (detProfile S κ) p r) ≠ ∞) (ht : t ≤ T) :
    (∫⁻ r in Ioc 0 (t:ℝ), kPower S κ p r) ≠ ∞ := by
  rw [lintegral_congr_ae (kPower_column hk hn he p t)]
  exact ne_top_of_le_ne_top hf (lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)))

/-- Both estimates for the same process, with the actual squared and
p-th spatial norms of the distributional convolution and the actual
spatial supremum. Only values of the input field up to T are used. -/
theorem distribution_moments (hw : ξ.White) (hz : ξ.Predictable Z)
    (z : StationaryOn P Z g T C) (a : PositiveFamily U T) (b : RepresentsOn U S T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (he : (∫⁻ r in Ioc 0 (T:ℝ), power2 (spectralLaw h) (F r)) ≠ ∞)
    (hi : ξ.IsIntegralProcess (lift S κ Z) X) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (hM : M ≠ ∞)
    (hu : ∀ r ∈ Ioc 0 (T:ℝ), spatialSup P p Z r ≤ M)
    (hf : (∫⁻ r in Ioc 0 (T:ℝ), columnPower (detProfile S κ) p r) ≠ ∞) (ht : t ≤ T) :
    let k := columnPower (detProfile S κ)
    let m := spatialSup P p Z
    moment P p (X t) ≠ ∞ ∧
    moment P p (X t) ≤ rosConstant ξ.ν p *
      max 1 ((∫⁻ r in Ioc 0 (t:ℝ), k 2 r) ^ (p/2-1)) *
      (∫⁻ r in Ioc 0 (t:ℝ), m r ^ p * (k 2 r + k p r)) ∧
    moment P p (X t) ≤ rosConstant ξ.ν p *
      ((∫⁻ r in Ioc 0 (t:ℝ), m r ^ (2:ℝ) * k 2 r) ^ (p/2) +
        ∫⁻ r in Ioc 0 (t:ℝ), m r ^ p * k p r) := by
  let _ := b.sfinite
  have h₂ := b.finite a hF A hn he
  have h₁ := window_power_finite h₂ t
  have h₃ := window_column_finite A.kernel.1 hn h₂ hf ht
  have hZ := spatialSup_inside P p Z ht
  have hM' : ∀ᵐ r ∂volume.restrict (Ioc 0 (t:ℝ)), spatialSup P p (upTo T Z) r ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hZ] with r hr hv
    rw [hv]
    exact hu r ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩
  have hS : HypothesisA P (upTo T Z) ((Ioc 0 (T:ℝ)).indicator g) :=
    ae_of_all _ (z.stopped hz.measurable)
  rw [← b.lift_eq] at hi
  have hfin := moment_finite_at hw hp hm A.kernel.1 (hz.upTo T) hS hM hM' h₁ h₃ (hi t)
  have hest := moment_estimates_at hw hp A.kernel.1 (hz.upTo T) hS hM hM' h₁ (hi t)
  have h2 := kPower_column A.kernel.1 hn h₂ 2 t
  have hq := kPower_column A.kernel.1 hn h₂ p t
  have hc (q : ℝ) {u v : ℝ → ℝ≥0∞} (huv : u =ᵐ[volume.restrict (Ioc 0 (t:ℝ))] v) :
      (∫⁻ r in Ioc 0 (t:ℝ), spatialSup P p (upTo T Z) r ^ q * u r) =
        ∫⁻ r in Ioc 0 (t:ℝ), spatialSup P p Z r ^ q * v r := by
    apply lintegral_congr_ae
    filter_upwards [hZ,huv] with r hr he'
    rw [hr,he']
  have hmix := hc p (h2.add hq)
  simp only [Pi.add_apply] at hmix
  rw [lintegral_congr_ae h2,hmix,hc 2 h2,hc p hq] at hest
  exact ⟨hfin,hest⟩

/-- Remark 5. The criterion uses the actual Lᵖ norm, including when
the integral defining its p-th power is infinite. -/
theorem distribution_criterion (hw : ξ.White) (a : PositiveFamily U T) (b : RepresentsOn U S T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (he : (∫⁻ r in Ioc 0 (T:ℝ), power2 (spectralLaw h) (F r)) ≠ ∞)
    (hi : ξ.IsIntegralProcess (lift S κ (fun _ => 1)) X) (hp : 2 ≤ p)
    (hv : 0 < markMoment ξ.ν 2) (t : ℝ≥0) :
    let k := columnPower (detProfile S κ)
    ((∫⁻ r in Ioc 0 (t:ℝ), k 2 r) = 0 → X t =ᵐ[P] 0) ∧
    (0 < (∫⁻ r in Ioc 0 (t:ℝ), k 2 r) →
      (moment P p (X t) ≠ ∞ ↔ markMoment ξ.ν p ≠ ∞ ∧
        (∫⁻ r in Ioc 0 (t:ℝ), k p r) ≠ ∞)) := by
  let _ := b.sfinite
  have h₂ := b.finite a hF A hn he
  have hν := mt (markMoment_eq_zero_iff ξ.noZero zero_lt_two).mpr hv.ne'
  have h := deterministic_criterion_at hw A.kernel.1 hn hν (window_power_finite h₂ t) (hi t) hp
  rw [lintegral_congr_ae (kPower_column A.kernel.1 hn h₂ 2 t),
    lintegral_congr_ae (kPower_column A.kernel.1 hn h₂ p t)] at h
  exact ⟨h.1,fun ht => h.2 ht.ne'⟩

end BJ2026
