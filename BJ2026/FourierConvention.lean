module

public import BJ2026.FourierDilation
public import BJ2026.TestCovariance
public import BJ2026.HermitianSpace

/-!
# Angular frequencies in the manuscript and unitary frequencies in Lean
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

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}


def paperFT (φ : Space d → ℂ) (ξ : Space d) :=
  ∫ x, Complex.exp ((-⟪x,ξ⟫ : ℝ) * Complex.I) * φ x

def paperInverse (φ : Space d → ℂ) (x : Space d) :=
  (((2*π)^d : ℝ)⁻¹ : ℂ) * paperFT φ (-x)

def angularSymbol (h : Space d → ℂ) (ξ : Space d) := h ((2*π:ℝ)⁻¹ • ξ)

theorem phase_angular (x ξ : Space d) :
    phase x ξ = Complex.exp ((-⟪x,(2*π:ℝ) • ξ⟫ : ℝ) * Complex.I) := by
  simp only [phase,Real.fourierChar_apply,real_inner_smul_right,mul_neg]

theorem paperFT_unitary (φ : Space d → ℂ) (ξ : Space d) :
    paperFT φ ((2*π:ℝ) • ξ) = 𝓕 φ ξ := by
  rw [← massFT_volume]
  simp only [massFT,paperFT,phase_angular]

theorem paperFT_eq (φ : Space d → ℂ) : paperFT φ = angularSymbol (𝓕 φ) := by
  funext ξ
  simp only [angularSymbol,← paperFT_unitary,smul_inv_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]

theorem paperFT_inversion (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    paperInverse (paperFT φ) x = φ x := by
  let F (ξ : Space d) := Complex.exp ((-⟪ξ,-x⟫ : ℝ) * Complex.I) * paperFT φ ξ
  change (((2*π)^d : ℝ)⁻¹ : ℂ) * (∫ ξ, F ξ) = φ x
  rw [← space_integral_dilate (by positivity : (0:ℝ)<2*π)]
  have hF (ξ) : F ((2*π:ℝ) • ξ) = phase ξ (-x) * 𝓕 φ ξ := by
    simp only [F,phase_angular,paperFT_unitary,fourier_coe,real_inner_smul_left,real_inner_smul_right]
  have he := congrArg (fun u : 𝓢(Space d,ℂ) => u x)
    (show 𝓕⁻ (𝓕 φ : 𝓢(Space d,ℂ)) = φ by rw [fourierInv_fourier_eq])
  simp only [fourierInv_coe,Real.fourierInv_eq_fourier_neg,← massFT_volume,massFT] at he
  simpa only [hF] using he

theorem angular_pair (F : Space d → ℂ) :
    (((2*π)^d : ℝ)⁻¹ : ℂ) * (∫ ξ, F ξ) = ∫ u, F ((2*π:ℝ) • u) :=
  (space_integral_dilate (by positivity) F).symm

theorem paper_spectral_integral (hm : Measurable h) (F : Space d → ℂ) :
    (((2*π)^d : ℝ)⁻¹ : ℂ) * (∫ ξ, F ξ * ((‖angularSymbol h ξ‖^2 : ℝ) : ℂ)) =
      ∫ u, F ((2*π:ℝ) • u) ∂spectralLaw h := by
  rw [angular_pair,spectralLaw_integral hm]
  simp only [angularSymbol,inv_smul_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]

theorem SpectralPair.angular_pairing (hk : SpectralPair κ h) (φ : 𝓢(Space d,ℂ)) :
    (∫ x, φ x * (κ x : ℂ)) =
      (((2*π)^d : ℝ)⁻¹ : ℂ) * ∫ ξ, angularSymbol h ξ * paperFT φ (-ξ) := by
  rw [angular_pair,hk.eq.inverse]
  simp only [angularSymbol,inv_smul_smul₀ (by positivity : (2*π:ℝ) ≠ 0),
    ← smul_neg,paperFT_unitary,fourierInv_coe,Real.fourierInv_eq_fourier_neg]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem A1.covariance_pairing (A : A1 κ h f) (φ : 𝓢(Space d,ℂ)) :
    (∫ x, φ x * (f x : ℂ)) =
      (((2*π)^d : ℝ)⁻¹ : ℂ) * ∫ ξ, paperFT φ ξ * ((‖angularSymbol h ξ‖^2 : ℝ) : ℂ) := by
  let _ := A.neg_spectral
  rw [paper_spectral_integral A.a.symbol.1,A.c.eq.inverse,
    ← spectralLaw_integral A.a.symbol.1,← integral_neg_eq_self]
  simp only [fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,paperFT_unitary]

theorem SpectralPair.convolution_pointwise (hk : SpectralPair κ h)
    (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    Integrable (fun u => phase (-x) u * 𝓕 φ u * h u) ∧
    cConv volume φ (complexify κ) x = ∫ u, phase (-x) u * 𝓕 φ u * h u := by
  have e (v : Space d) : 𝓕 (𝓕 φ) v = φ (-v) := by
    have he := congrArg (fun u : 𝓢(Space d,ℂ) => u (-v))
      (show 𝓕⁻ (𝓕 φ : 𝓢(Space d,ℂ)) = φ by rw [fourierInv_fourier_eq])
    simpa only [fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,fourier_coe] using he
  let u := shiftTest (-x) (𝓕 (𝓕 φ))
  have h₁ (y : Space d) : u y = φ (x-y) := by
    simp only [u,shiftTest_apply,e,← sub_eq_add_neg,neg_sub]
  have h₂ (ξ : Space d) : 𝓕⁻ u ξ = phase (-x) ξ * 𝓕 φ ξ := by
    simp only [u,inverse_shift,fourierInv_fourier_eq]
  constructor
  · refine (hk.symbol.mul_test (𝓕⁻ u)).congr (ae_of_all _ fun ξ => ?_)
    simp only [h₂,mul_comm]
  · rw [cConv,← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel,complexify]
    simpa only [h₁,h₂] using hk.eq.inverse u

theorem SpectralPair.paper_inverse (hk : SpectralPair κ h)
    (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    cConv volume φ (complexify κ) x = paperInverse (fun ξ => paperFT φ ξ * angularSymbol h ξ) x := by
  rw [(hk.convolution_pointwise φ x).2,paperInverse,paperFT,angular_pair]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [phase_symm (-x),phase_angular,angularSymbol,real_inner_smul_left,
    real_inner_smul_right,inv_smul_smul₀ (by positivity : (2*π:ℝ) ≠ 0),paperFT_unitary,
    fourier_coe,mul_assoc]

end BJ2026
