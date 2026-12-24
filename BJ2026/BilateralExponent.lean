module

public import BJ2026.GammaBasis

/-!
# Example 2. The positive and negative half-lines in the Lévy exponent
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  {d : ℕ} {ξ : Noise d P} {D : Set (ST d)}

theorem bilateral_integral {F : ℝ → ℂ} (hf : Measurable F)
    (hp : Integrable F (gammaMarks a b))
    (hn : Integrable (fun x => F (-x)) (gammaMarks a c)) :
    (∫ x, F x ∂bilateralMarks a b c) =
      (∫ x, F x ∂gammaMarks a b) + ∫ x, F (-x) ∂gammaMarks a c := by
  have h : Measurable (fun x : ℝ => -x) := measurable_id.neg
  rw [bilateralMarks,integral_add_measure hp
    ((integrable_map_measure hf.aestronglyMeasurable h.aemeasurable).mpr hn),
    integral_map h.aemeasurable hf.aestronglyMeasurable]

theorem bilateral_first (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ x, x ∂bilateralMarks a b c) = a/b - a/c := by
  have h : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have hi : Integrable (fun x : ℝ => x) ((gammaMarks a c).map (fun x => -x)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable h.aemeasurable).mpr
      (gamma_mark_integrable ha hc).neg
  rw [bilateralMarks,integral_add_measure (f := fun x : ℝ => x) (gamma_mark_integrable ha hb) hi,
    integral_map (f := fun x : ℝ => x) h.aemeasurable measurable_id.aestronglyMeasurable,integral_neg,
    gamma_mark_first ha hb,gamma_mark_first ha hc,sub_eq_add_neg]

theorem varianceGamma_first (θ : ℝ) (hs : 0 < σ) (hv : 0 < v) :
    (∫ x, x ∂varianceGammaMarks θ σ v) = θ := by
  obtain ⟨hp,hn⟩ := rates_positive θ hs hv
  rw [varianceGammaMarks,bilateral_first (by positivity) (by positivity) (by positivity)]
  calc
    _ = cPlus θ σ v - cMinus θ σ v := by field_simp
    _ = _ := rates_difference θ σ v

theorem bilateral_exponent (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u : ℝ) :
    rawExponent (bilateralMarks a b c) u =
      rawExponent (gammaMarks a b) u + rawExponent (gammaMarks a c) (-u) := by
  have h (x : ℝ) : LevyIntegration.phase u (-x) = LevyIntegration.phase (-u) x := by
    simp [LevyIntegration.phase]
  unfold rawExponent
  rw [bilateral_integral (F := fun x => LevyIntegration.phase u x - 1) (c := c) ((LevyIntegration.phase_continuous u).sub continuous_const).measurable
    (rawExponent_integrable (gamma_mark_integrable ha hb) u) (by
      simp only [h]
      exact rawExponent_integrable (gamma_mark_integrable ha hc) (-u))]
  simp only [h]

theorem bilateral_log (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u : ℝ) :
    rawExponent (bilateralMarks a b c) u =
      -(a:ℂ) * log ((1-I*u/b)*(1-I*↑(-u)/c)) := by
  have hp := gamma_right_half b u
  have hn := gamma_right_half c (-u)
  have hp' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hp))
  have hn' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hn))
  rw [bilateral_exponent ha hb hc,gamma_raw_exponent ha hb,gamma_raw_exponent ha hc,
    log_mul (slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl hp)))
      (slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl hn))) ⟨by linarith, by linarith⟩,mul_add]

theorem varianceGamma_exponent (θ : ℝ) (hs : 0 < σ) (hv : 0 < v) (u : ℝ) :
    rawExponent (varianceGammaMarks θ σ v) u =
      -(↑(1/v:ℝ) : ℂ) * log (1 - I*u*θ*v + (u:ℂ)^2 * (σ:ℂ)^2 * v/2) := by
  obtain ⟨hp,hn⟩ := rates_positive θ hs hv
  rw [varianceGammaMarks,bilateral_log (by positivity) (by positivity) (by positivity),
    ← varianceGammaFactor θ σ u hv]
  push_cast
  simp only [one_div,div_inv_eq_mul,mul_neg,neg_mul,sub_neg_eq_add,mul_assoc]

end BJ2026
