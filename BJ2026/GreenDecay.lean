module

public import BJ2026.GreenStep
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Decay of the shifted Dalang integral via Bessel convolution and the Riemann–Lebesgue lemma
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}


def besselMeasure (d : ℕ) := spatialLaw (fun x => ‖bessel d 1 x‖ₑ)

theorem besselMeasure_rapid (hd : 0 < d) : RapidMeasure (besselMeasure d) :=
  bessel_rapid hd zero_lt_one

theorem green_bessel (u : Space d) :
    ‖measureFT (besselMeasure d) u‖ₑ ^ (2:ℝ) = greenWeight 1 u := by
  rw [besselMeasure,measureFT_density (bessel_meas _ _) (bessel_nonneg _),
    bessel_fourier d zero_lt_one,ENNReal.rpow_two,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _),besselH,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    bessel_one_square,ENNReal.ofReal_inv_of_pos (by positivity)]
  rfl

theorem dalang_bessel (h : Space d → ℂ) :
    spectralPower (besselMeasure d) h = ∫⁻ u, greenWeight 1 u * symbolDensity h u := by
  simp only [spectralPower_eq,green_bessel,symbolDensity]

theorem green_bessel_energy (hd : 0 < d) (A : SpectralPair κ h) (x : Space d) :
    greenStep h 1 x = power2 volume (modConv (besselMeasure d) κ x) := by
  rw [greenStep_spectral A measurable_one,(modConv_weak (besselMeasure_rapid hd) A x).energy]
  simp only [power2,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le,
    green_bessel,symbolDensity,Pi.one_apply,mul_one]

theorem green_symmetric (hd : 0 < d) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (b : Dalang h) :
    SymmetricStep (greenMeasure d) (greenJump h) := by
  let _ := (besselMeasure_rapid hd).finite
  refine ⟨greenJump_meas b.meas,greenJump_symm _,_,b.finite,fun x => ?_⟩
  rw [← dalang_bessel,← spatial_power (besselMeasure_rapid hd) A hn]
  exact (green_bessel_energy hd A x).trans_le (modConv_energy _ _ _)

theorem modConv_fourier (κ : Space d → ℝ) (x y : Space d) :
    modConv (besselMeasure d) κ x y =
      𝓕 (fun z => (bessel d 1 z : ℂ) * (κ (y-z) : ℂ)) x := by
  rw [modConv,besselMeasure,spatialLaw,cConv,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun z => ‖bessel d 1 z‖ₑ) from (bessel_meas _ _).eNorm)
    (ae_of_all _ fun _ => eNorm_lt_top),← massFT_volume,massFT]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [complexify]
  rw [Real.eNorm_of_nonneg (bessel_nonneg _ _),ENNReal.toReal_ofReal (bessel_nonneg _ _),
    Complex.real_smul,mul_left_comm]

theorem modConv_vanish (κ : Space d → ℝ) (y : Space d) :
    Tendsto (fun x => ‖modConv (besselMeasure d) κ x y‖ₑ ^ (2:ℝ))
      (cocompact (Space d)) (𝓝 0) := by
  let f (z : Space d) := (bessel d 1 z : ℂ) * (κ (y-z) : ℂ)
  have he : Tendsto (𝓕 f) (cocompact (Space d)) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact f
  simp_rw [modConv_fourier,← ofReal_norm]
  simpa only [norm_zero,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos zero_lt_two] using
    (ENNReal.tendsto_ofReal he.norm).ennrpow_const (2:ℝ)

theorem green_decay (hd : 0 < d) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (b : Dalang h) :
    Tendsto (greenStep h 1) (cocompact (Space d)) (𝓝 0) := by
  have : (cocompact (Space d)).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0:Space d)]
    infer_instance
  let μ := besselMeasure d
  have hr := besselMeasure_rapid hd
  let _ := hr.finite
  have hc : spatialCost μ κ ≠ ∞ := ((spatial_power hr A hn).trans (dalang_bessel h)).trans_ne b.finite
  have he := funext (green_bessel_energy hd A)
  rw [he,show (𝓝 (0:ℝ≥0∞)) = 𝓝 (∫⁻ _ : Space d, (0:ℝ≥0∞)) by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence _ ?_ ?_ hc ?_
  · exact Eventually.of_forall fun x => ((cConv_meas (phase_rapid hr x).meas
      A.kernel.ofReal.1).eNorm.pow_const _)
  · filter_upwards with x
    filter_upwards with w
    refine ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans ?_) zero_lt_two.le
    simp only [eNorm_mul,eNorm_phase,one_mul,complexify,eNorm_complex_ofReal,μ,le_refl]
  · exact ae_of_all _ (modConv_vanish κ)

theorem green_vanish (hd : 0 < d) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (b : Dalang h) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → greenStep h 1 x ≤ ε := by
  have he := (green_decay hd A hn b).eventually (gt_mem_nhds hε)
  rw [← comap_dist_left_atTop_eq_cocompact (0:Space d),eventually_comap,eventually_atTop] at he
  obtain ⟨R,hR⟩ := he
  exact ⟨R,fun x hx => (hR ‖x‖ hx x (by simp)).le⟩

end BJ2026
