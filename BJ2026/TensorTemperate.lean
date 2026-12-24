module

public import BJ2026.LineCoordinates
public import BJ2026.Correlation

/-!
# Tempered products and translated tensor tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {k f : Fin d → Space 1 → ℝ} {h g : Fin d → Space 1 → ℂ}
  {K F G H : Space d → ℂ} {u : ℕ → 𝓢(Space 1,ℂ)}

theorem tensorFn_weight (l : Fin d → ℝ) (hl : ∀ i, 0 < l i) (x : Space d) :
    (1+‖x‖^2)^(-(1+∑ i, l i)) ≤ ∏ i, (1+‖axisPoint i x‖^2)^(-l i) := by
  refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (show -(1+∑ i, l i) ≤ -∑ i, l i by linarith)).trans ?_
  rw [← Finset.sum_neg_distrib,Real.rpow_sum_of_pos (by positivity)]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  exact fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (axisPoint_norm i x) _) _)
    (neg_nonpos.mpr (hl i).le)

theorem tensorFn_tempered {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {p : Fin d → Space 1 → 𝕜} (hp : ∀ i, tempered (p i)) : tempered (tensorFn p) := by
  have hm := tensorFn_meas (fun i => (hp i).1)
  choose l hl hi using fun i => (hp i).2
  let q (i : Fin d) (y : Space 1) := (1+‖y‖^2)^(-l i) * ‖p i y‖
  have hi' : Integrable (tensorFn q) := tensorFn_integrable hi
  refine ⟨hm,1+∑ i, l i,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ => (hl i).le)),hi'.mono' ?_ (ae_of_all _ fun x => ?_)⟩
  · exact (((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const _).mul
      hm.norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity),tensorFn,tensorFn,norm_prod]
    unfold q
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (tensorFn_weight l hl x)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

def tensorTest (p : Fin d → 𝓢(Space 1,ℂ)) := tensorFn fun i => ⇑(p i)

def tensorFT (p : Fin d → 𝓢(Space 1,ℂ)) := tensorFn fun i => fun x => 𝓕 (p i) x

theorem tensorTest_integrable (p : Fin d → 𝓢(Space 1,ℂ)) : Integrable (tensorTest p) :=
  tensorFn_integrable fun i => (p i).integrable

theorem tensorFT_integrable (p : Fin d → 𝓢(Space 1,ℂ)) (hh : ∀ i, tempered (h i)) :
    Integrable (fun x => tensorFT p x * tensorFn h x) := by
  have hi := tensorFn_integrable (fun i => (hh i).mul_test (𝓕 (p i)))
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [tensorFT,tensorFn,Finset.prod_mul_distrib,mul_comm]

theorem tensorTest_meas (p : Fin d → 𝓢(Space 1,ℂ)) : Measurable (tensorTest p) :=
  tensorFn_meas fun i => (p i).continuous.measurable

theorem tensorFT_meas (p : Fin d → 𝓢(Space 1,ℂ)) : Measurable (tensorFT p) :=
  tensorFn_meas fun i => (𝓕 (p i)).continuous.measurable

theorem translated_test {a b : Space d → ℂ} (he : WeakTransform a b)
    (φ : 𝓢(Space d,ℂ)) (y : Space d) :
    (∫ x, phase y x * 𝓕 φ x * a x) = ∫ x, φ (x-y) * b x := by
  have e := he.test (shiftTest (-y) φ)
  have hs : ⇑(shiftTest (-y) φ) = (fun w => φ (w-y)) := by
    funext w
    rw [shiftTest_apply,sub_eq_add_neg]
  simp only [fourier_coe,hs,ft_translate] at e
  simpa only [fourier_coe] using e

theorem tensor_translation (p : Fin d → 𝓢(Space 1,ℂ))
    (he : ∀ i, WeakTransform (h i) (g i)) (y : Space d) :
    (∫ x, phase y x * tensorFT p x * tensorFn h x) =
      ∫ x, tensorTest p (x-y) * tensorFn g x := by
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun i _ => translated_test (he i) (p i) (axisPoint i y))
  rw [← tensorFn_integral (fun i x => phase (axisPoint i y) x * 𝓕 (p i) x * h i x),
    ← tensorFn_integral (fun i x => p i (x-axisPoint i y) * g i x)] at e
  simpa only [tensorFT,tensorTest,tensorFn,axisPoint_sub,phase_product y,Finset.prod_mul_distrib]
    using e

end BJ2026
