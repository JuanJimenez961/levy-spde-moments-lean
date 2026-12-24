module

public import BJ2026.PairCoordinates

/-!
# Weak derivatives and volume-preserving linear changes of variables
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

open LineDeriv
variable {D : Fin d → Space d → ℝ} {i : Fin d}

variable {K R U₁ U₂ : PairSpace d → ℝ} {A B : Fin d → PairSpace d → ℝ}
  {p p' : PairSpace d} {Φ : 𝓢(PairSpace d,ℂ)}

/-- Weak directional derivative on the product with Lebesgue measure.
The tests are arbitrary Schwartz functions of the two variables. -/
def WeakDir (K : PairSpace d → ℝ) (p : PairSpace d) (R : PairSpace d → ℝ) :=
  ∀ Φ : 𝓢(PairSpace d,ℂ), (∫ z, Φ z * (R z : ℂ)) =
    -(∫ z, (∂_{p} Φ) z * (K z : ℂ))

theorem pair_test_integrable (U : MemLp K 2 volume) (Φ : 𝓢(PairSpace d,ℂ)) :
    Integrable (fun z => Φ z * (K z : ℂ)) volume := by
  let _ : (volume : Measure (PairSpace d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact (Φ.memLp 2 volume).integrable_mul (U.ofReal (K := ℂ))

theorem WeakDir.change (h : WeakDir K p R) (T : PairSpace d ≃L[ℝ] PairSpace d)
    (hi : Function.Involutive T) (hm : MeasurePreserving T volume volume) :
    WeakDir (K ∘ T) (T p) (R ∘ T) := by
  intro Φ
  have he := h (compCLMOfContinuousLinearEquiv ℂ T Φ)
  rw [lineDerivOp_compCLMOfContinuousLinearEquiv] at he
  rw [← hm.integral_comp T.toHomeomorph.measurableEmbedding (fun z => Φ z * ((R ∘ T) z : ℂ)),
    ← hm.integral_comp T.toHomeomorph.measurableEmbedding
      (fun z => (∂_{T p} Φ : 𝓢(PairSpace d,ℂ)) z * ((K ∘ T) z : ℂ))]
  simp only [Function.comp_apply,show ∀ z, T (T z) = z from hi]
  exact he

theorem WeakDir.combine (h : WeakDir K p U₁) (h' : WeakDir K p' U₂)
    (hk : MemLp K 2 volume) (h₁ : MemLp U₁ 2 volume) (h₂ : MemLp U₂ 2 volume) (r s : ℝ) :
    WeakDir K (r • p + s • p') (fun z => r * U₁ z + s * U₂ z) := by
  intro Φ
  have he (z : PairSpace d) : (∂_{r • p + s • p'} Φ) z =
      (r:ℂ) * (∂_{p} Φ) z + (s:ℂ) * (∂_{p'} Φ) z := by
    simp only [lineDerivOp_apply_eq_fderiv,map_add,map_smul,Complex.real_smul]
  have hl (z) : Φ z * ((↑(r * U₁ z + s * U₂ z)) : ℂ) =
      r * (Φ z * (U₁ z : ℂ)) + s * (Φ z * (U₂ z : ℂ)) := by push_cast; ring
  simp_rw [hl,he,add_mul,mul_assoc]
  rw [integral_add ((pair_test_integrable h₁ Φ).const_mul _) ((pair_test_integrable h₂ Φ).const_mul _),
    integral_add ((pair_test_integrable hk (∂_{p} Φ)).const_mul _)
      ((pair_test_integrable hk (∂_{p'} Φ)).const_mul _)]
  simp only [integral_const_mul,h Φ,h' Φ]
  ring

structure PairH1 (K : PairSpace d → ℝ) (A B : Fin d → PairSpace d → ℝ) : Prop where
  meas : Measurable K
  square : MemLp K 2 volume
  leftMeas : ∀ i, Measurable (A i)
  rightMeas : ∀ i, Measurable (B i)
  left : ∀ i, MemLp (A i) 2 volume
  right : ∀ i, MemLp (B i) 2 volume
  dx : ∀ i, WeakDir K (coordVec i,0) (A i)
  dy : ∀ i, WeakDir K (0,coordVec i) (B i)

end BJ2026
