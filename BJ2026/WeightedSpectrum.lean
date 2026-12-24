module

public import BJ2026.ShiftTemperate
public import BJ2026.TensorTemperate
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Temperate growth of the spectral convolution in Section 3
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

variable {τ ν : Measure (Space d)} {g₀ : Space d → ℝ} {n : ℕ} {u₀ : 𝓢(Space d,ℂ)}

theorem spectral_translate (A : A1 κ h f) (u : 𝓢(Space d,ℂ)) (y : Space d) :
    (∫ x, u (x+y) ∂spectralLaw h) =
      ∫ x, conj (phase x y) * 𝓕 u x * (f x : ℂ) := by
  rw [spectralLaw_integral A.a.symbol.1]
  simpa only [sub_neg_eq_add,phase_neg,phase_symm y] using (translated_test A.c.eq u (-y)).symm

theorem shift_spectral_bound (A : A1 κ h f) (hu : ∀ x, onPositiveAxis (u₀ x))
    (y : Space d) : (∫⁻ x, ‖u₀ (x+y)‖ₑ ∂spectralLaw h) ≤
      ∫⁻ x, ‖(f x : ℂ) * 𝓕 u₀ x‖ₑ := by
  let _ := spectralLaw_tempered A
  have hi : Integrable (fun x => u₀ (x+y)) (spectralLaw h) :=
    (shiftTest y u₀).integrable
  have he : ‖∫ x, u₀ (x+y) ∂spectralLaw h‖ₑ = ∫⁻ x, ‖u₀ (x+y)‖ₑ ∂spectralLaw h := by
    rw [← ofReal_norm]
    have hp : (↑(∫ x, ‖u₀ (x+y)‖ ∂spectralLaw h) : ℂ) = ∫ x, u₀ (x+y) ∂spectralLaw h := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun x => hu _)
    rw [← hp,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  rw [← he,spectral_translate A]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  apply lintegral_mono
  intro x
  simp [← ofReal_norm,phase_norm,mul_comm]

theorem conv_shift_bound [SFinite μ] [IsFiniteMeasure τ] (hm : Measurable F)
    (hb : ∀ y, (∫⁻ x, F (x+y) ∂μ) ≤ C) (y : Space d) :
    (∫⁻ x, F (x+y) ∂μ.conv τ) ≤ C * τ univ := by
  rw [Measure.conv_comm,Measure.lintegral_conv (show Measurable (fun x => F (x+y)) from
    hm.comp (measurable_id.add measurable_const)),← lintegral_const]
  refine lintegral_mono fun z => ?_
  simpa only [add_comm z,add_assoc] using hb (z+y)

/-- No spatial moments of the finite spectral measure of Z enter this step. -/
theorem spectral_conv_tempered (A : A1 κ h f) (τ : Measure (Space d)) [IsFiniteMeasure τ] :
    ((spectralLaw h).conv τ).HasTemperateGrowth := by
  let _ := temperate_sigmaFinite (spectralLaw_tempered A)
  obtain ⟨u,hu,h₁,_⟩ := smallBump (d := d) Filter.univ_mem
  have h₀ : (∫⁻ x, ‖u x‖ₑ) ≠ 0 := by
    have he := ofReal_integral_eq_lintegral_ofReal (u.integrable (μ := volume)).norm
      (ae_of_all _ fun _ => norm_nonneg _)
    simp only [ofReal_norm,h₁,ENNReal.ofReal_one] at he
    exact he.symm.trans_ne one_ne_zero
  have hc := ((hasFiniteIntegral_def _ _).mp
    (A.c.kernel.ofReal.mul_test (𝓕 u)).hasFiniteIntegral).ne
  exact uniform_shift_temperate u.continuous.measurable.eNorm h₀
    (ENNReal.mul_ne_top hc (measure_ne_top τ univ))
    (conv_shift_bound u.continuous.measurable.eNorm
      (shift_spectral_bound A (fun x => (hu x).symm)))

end BJ2026
