module

public import BJ2026.Twisted
public import BJ2026.Energy

/-!
# Theorem 4.1. The physical convolution estimate and the power kernel
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
variable {p q : ℝ}

/-- The power kernel with its pointwise extended value, including the origin. -/
def powerKernel (κ : Space d → ℝ) (p : ℝ) (r : Space d) : ℝ≥0∞ :=
  (∫⁻ w, (‖κ w‖ₑ * ‖κ (w+r)‖ₑ) ^ (p/2)) ^ (p/2)⁻¹

theorem powerKernel_two (κ : Space d → ℝ) : powerKernel κ 2 = auto κ := by
  ext
  simp [powerKernel,auto]

theorem powerKernel_meas (hk : Measurable κ) (p : ℝ) :
    Measurable (powerKernel κ p) :=
  (((hk.comp measurable_snd).eNorm.mul
    (hk.comp (measurable_snd.add measurable_fst)).eNorm).pow_const
      (p/2)).lintegral_prod_right'.pow_const _

theorem powerKernel_sub (κ : Space d → ℝ) (p : ℝ) (y z : Space d) :
    (∫⁻ w, (‖κ (w-y)‖ₑ * ‖κ (w-z)‖ₑ) ^ (p/2)) ^ (p/2)⁻¹ =
      powerKernel κ p (y-z) := by
  unfold powerKernel
  rw [← lintegral_sub_right_eq_self (fun w => (‖κ w‖ₑ * ‖κ (w + (y-z))‖ₑ) ^ (p/2)) y]
  simp only [sub_add_sub_cancel]

/-- Nonnegativity of the fundamental solution enters through the use
of a positive spatial measure. The measure may charge Lebesgue null sets. -/
theorem powerKernel_bound (μ : Measure (Space d)) [SFinite μ] (hk : Measurable κ)
    (hp : 2 ≤ p) :
    (∫⁻ w, (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ p) ^ (p/2)⁻¹ ≤
      ∫⁻ y, ∫⁻ z, powerKernel κ p (y-z) ∂μ ∂μ := by
  let F (w : Space d) (b : Space d × Space d) :=
    ‖κ (w-b.1)‖ₑ * ‖κ (w-b.2)‖ₑ
  have hm : Measurable (Function.uncurry F) :=
    (hk.comp (measurable_fst.sub measurable_snd.fst)).eNorm.mul
      (hk.comp (measurable_fst.sub measurable_snd.snd)).eNorm
  have he (w : Space d) :
      (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ p = (∫⁻ b, F w b ∂μ.prod μ) ^ (p/2) := by
    have hb := (hk.comp (measurable_const (a := w) |>.sub measurable_id)).eNorm
    rw [show (∫⁻ b, F w b ∂μ.prod μ) = _ from lintegral_prod_mul
      (μ := μ) (ν := μ) hb.aemeasurable hb.aemeasurable]
    rw [← sq,← ENNReal.rpow_two,← ENNReal.rpow_mul,show 2*(p/2) = p by ring]
    rfl
  simp_rw [he]
  have hq : 1 ≤ p/2 := by linarith
  have h0 := zero_lt_one.trans_le hq
  have H := ENNReal.rpow_le_rpow
    (minkowski_power (P := volume) (μ := μ.prod μ) hq hm) (inv_pos.mpr h0).le
  rw [ENNReal.rpow_rpow_inv h0.ne',lintegral_prod _
    ((hm.pow_const (p/2)).lintegral_prod_left'.pow_const _).aemeasurable] at H
  simpa only [Function.uncurry_apply_pair,F,powerKernel_sub] using H

/-- The p = 2 assertion applies to signed distributions, through
the distributional Fourier transform of their convolution. -/
theorem linear_two {u g : Space d → ℂ}
    (htr : WeakTransform u (fun ξ => g ξ * h ξ)) :
    power2 volume u = ∫⁻ ξ, ‖g ξ‖ₑ ^ (2:ℝ) * ‖h ξ‖ₑ ^ (2:ℝ) := by
  rw [htr.energy]
  simp only [power2,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]

/-- A3 in unitary coordinates. The positive spectral measure need
not be absolutely continuous. -/
structure A3 (κ : Space d → ℝ) (p : ℝ) (τ : Measure (Space d)) : Prop where
  finite : ∀ᵐ r ∂volume, powerKernel κ p r ≠ ∞
  kernel : tempered (fun r => (powerKernel κ p r).toReal)
  spectrum : τ.HasTemperateGrowth
  test (φ : 𝓢(Space d,ℂ)) :
    (∫ r, 𝓕 φ r * ((powerKernel κ p r).toReal : ℂ)) = ∫ ξ, φ ξ ∂τ

end BJ2026
