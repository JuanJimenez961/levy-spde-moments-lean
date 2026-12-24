module

public import BJ2026.BrownianTransform
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Second moments at deterministic and random times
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

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}

variable [IsProbabilityMeasure Q] {s : ℝ}

theorem timeChange_memLp (hb : IsPreBrownianReal W Q) (θ σ t : ℝ) :
    MemLp (timeChange W θ σ t) 2 Q :=
  (memLp_const _).add ((hb.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _)

theorem timeChange_mean (hb : IsPreBrownianReal W Q) (θ σ t : ℝ) :
    (∫ ω, timeChange W θ σ t ω ∂Q) = θ*t := by
  unfold timeChange
  rw [integral_add (integrable_const _) ((hb.integrable_eval _).const_mul _),
    integral_const_mul σ,hb.integral_eval]
  simp

theorem timeChange_covariance (hb : IsPreBrownianReal W Q) (θ σ : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    covariance (timeChange W θ σ s) (timeChange W θ σ t) Q = σ^2 * min s t := by
  unfold timeChange
  rw [covariance_const_add_left ((hb.integrable_eval _).const_mul _),
    covariance_const_add_right ((hb.integrable_eval _).const_mul _),
    covariance_const_mul_left,covariance_const_mul_right,hb.covariance_eval,
    NNReal.coe_min,Real.coe_toNNReal _ hs,Real.coe_toNNReal _ ht,sq,mul_assoc]

theorem timeChange_product (hb : IsPreBrownianReal W Q) (θ σ : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ ω, timeChange W θ σ s ω * timeChange W θ σ t ω ∂Q) =
      σ^2 * min s t + θ^2 * (s*t) := by
  have h := timeChange_covariance hb θ σ hs ht
  rw [covariance_eq_sub (timeChange_memLp hb _ _ _) (timeChange_memLp hb _ _ _),
    timeChange_mean hb,timeChange_mean hb] at h
  rw [show θ^2 * (s*t) = θ*s * (θ*t) by ring]
  exact sub_eq_iff_eq_add.mp h

variable [IsProbabilityMeasure P]

theorem productChange_memLp (hb : IsBrownianReal W Q)
    (hx : MemLp X 2 P) (hp : ∀ᵐ x ∂P, 0 ≤ X x) (θ σ : ℝ) :
    MemLp (productChange W θ σ X) 2 (P.prod Q) := by
  have hm := productChange_meas hb hx.aemeasurable θ σ
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (timeChange_memLp hb.toIsPreBrownianReal θ σ (X x)).integrable_sq,?_⟩
  apply (((hx.integrable (by norm_num)).const_mul (σ^2)).add
    (hx.integrable_sq.const_mul (θ^2))).congr
  filter_upwards [hp] with x h
  simp only [Pi.add_apply,productChange,Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
  simpa only [sq,min_self] using!
    (timeChange_product hb.toIsPreBrownianReal θ σ h h).symm

theorem productChange_mean (hb : IsBrownianReal W Q)
    (hx : MemLp X 2 P) (hp : ∀ᵐ x ∂P, 0 ≤ X x) (θ σ : ℝ) :
    (∫ q, productChange W θ σ X q ∂P.prod Q) = θ * ∫ x, X x ∂P := by
  rw [integral_prod _ ((productChange_memLp hb hx hp θ σ).integrable (by norm_num)),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => timeChange_mean hb.toIsPreBrownianReal θ σ (X x))

theorem clock_min_integrable (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    Integrable (fun ω => min (X ω) (Y ω)) P :=
  (hx.integrable (by norm_num)).inf (hy.integrable (by norm_num))

theorem productChange_product (hb : IsBrownianReal W Q)
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hxp : ∀ᵐ x ∂P, 0 ≤ X x) (hyp : ∀ᵐ x ∂P, 0 ≤ Y x) (θ σ : ℝ) :
    (∫ q, (productChange W θ σ X * productChange W θ σ Y) q ∂P.prod Q) =
      σ^2 * (∫ x, min (X x) (Y x) ∂P) + θ^2 * ∫ x, (X*Y) x ∂P := by
  have h := (productChange_memLp hb hx hxp θ σ).integrable_mul (productChange_memLp hb hy hyp θ σ)
  rw [integral_prod _ h,← integral_const_mul,← integral_const_mul,
    ← integral_add ((clock_min_integrable hx hy).const_mul _) ((hx.integrable_mul hy).const_mul _)]
  apply integral_congr_ae
  filter_upwards [hxp,hyp] with x h₁ h₂
  exact timeChange_product hb.toIsPreBrownianReal θ σ h₁ h₂

end BJ2026
