module

public import BJ2026.WeakTransform

/-!
# Translations and characters in the bilinear Fourier convention
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


open scoped Real
open Function
/-- In these coordinates the negative exponential contains 2π. -/
def phase (x ξ : Space d) : ℂ := 𝐞 (-⟪x,ξ⟫)

@[simp] theorem phase_norm (x ξ : Space d) : ‖phase x ξ‖ = 1 := Circle.norm_coe _

theorem phase_continuous : Continuous (fun a : Space d × Space d => phase a.1 a.2) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_fst.inner continuous_snd).neg)

theorem phase_add (x y ξ : Space d) : phase (x+y) ξ = phase x ξ * phase y ξ := by
  simp [phase,inner_add_left,mul_comm,AddChar.map_add_eq_mul]

theorem phase_add' (x y ξ : Space d) : phase x (y+ξ) = phase x y * phase x ξ := by
  simp [phase,inner_add_right,mul_comm,AddChar.map_add_eq_mul]

theorem phase_symm (x y : Space d) : phase x y = phase y x := by rw [phase,phase,real_inner_comm]

theorem phase_neg (x y : Space d) : phase (-x) y = conj (phase x y) := by
  simp [phase]

def shiftTest (y : Space d) : 𝓢(Space d,ℂ) →L[ℂ] 𝓢(Space d,ℂ) :=
  compCLMOfAntilipschitz ℂ (HasTemperateGrowth.id.add (.const y))
    (isometry_add_right y).antilipschitzWith

@[simp] theorem shiftTest_apply (y x : Space d) (φ : 𝓢(Space d,ℂ)) :
    shiftTest y φ x = φ (x+y) := rfl

theorem inverse_shift (y : Space d) (φ : 𝓢(Space d,ℂ)) (ξ : Space d) :
    𝓕⁻ (shiftTest y φ) ξ = phase y ξ * 𝓕⁻ φ ξ := by
  have e := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume
    (-innerₗ (Space d)) (φ : Space d → ℂ) y) ξ
  rw [Circle.smul_def,smul_eq_mul] at e
  rw [fourierInv_coe,fourierInv_coe]
  exact e

variable {k h : Space d → ℂ}

theorem WeakTransform.shift (hkh : WeakTransform k h) (φ : 𝓢(Space d,ℂ)) (y : Space d) :
    (∫ w, 𝓕 φ w * k (w-y)) = ∫ ξ, phase y ξ * φ ξ * h ξ := by
  rw [← integral_add_right_eq_self _ y]
  simp only [add_sub_cancel_right]
  have e := hkh.inverse (shiftTest y (𝓕 φ))
  simpa only [inverse_shift,fourierInv_fourier_eq,shiftTest_apply] using e

/-- Assumption A1 written separately so that (a) and (b) can be used alone. -/
structure SpectralPair (k : Space d → ℝ) (h : Space d → ℂ) : Prop where
  kernel : tempered k
  symbol : tempered h
  eq : WeakTransform (fun x => (k x : ℂ)) h

structure A1 (k : Space d → ℝ) (h : Space d → ℂ) (f : Space d → ℝ) : Prop where
  a : SpectralPair k h
  b : tempered (fun ξ => ‖h ξ‖^2)
  c : SpectralPair f (fun ξ => ((‖h ξ‖^2 : ℝ) : ℂ))
  pos : ∀ x, 0 ≤ f x

end BJ2026
