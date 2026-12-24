module

public import BJ2026.HomogeneousExponent

/-!
# Weak derivatives on the real Euclidean space and their Fourier multipliers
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

def coordVec (i : Fin d) : Space d := EuclideanSpace.single i 1

theorem coord_inner (i : Fin d) (x : Space d) : ⟪x,coordVec i⟫ = x i := by
  rw [coordVec,EuclideanSpace.inner_single_right,one_mul,conj_trivial]

def partialSymbol (i : Fin d) (ψ : Space d → ℂ) (x : Space d) : ℂ :=
  (2 * π * Complex.I) * (x i : ℂ) * ψ x

theorem partialSymbol_meas (i : Fin d) (hm : Measurable ψ) :
    Measurable (partialSymbol i ψ) := by
  unfold partialSymbol
  fun_prop

theorem partialSymbol_local (i : Fin d) (hi : LocallyIntegrable ψ volume) :
    LocallyIntegrable (partialSymbol i ψ) volume :=
  hi.continuous_mul (show Continuous (fun x : Space d => (2 * π * Complex.I) * (x i : ℂ)) by
    fun_prop)

theorem partialSymbol_inner (u : 𝓢(Space d,ℂ)) (i : Fin d) (x : Space d) :
    𝓕⁻ (∂_{coordVec i} u) x = -partialSymbol i ⇑(𝓕⁻ u : 𝓢(Space d,ℂ)) x := by
  have hm : Function.HasTemperateGrowth (fun x => ⟪x,coordVec i⟫) :=
    ((innerSL ℝ).flip (coordVec i)).hasTemperateGrowth
  rw [fourierInv_lineDerivOp_eq,smul_apply,smulLeftCLM_apply_apply hm,coord_inner,
    Complex.real_smul,smul_eq_mul,partialSymbol]
  ring

def WeakPartial (k : Space d → ℝ) (i : Fin d) (f : Space d → ℝ) :=
  ∀ u : 𝓢(Space d,ℂ), (∫ x, u x * complexify f x) =
    -(∫ x, (∂_{coordVec i} u) x * complexify k x)

theorem WeakTransform.partial_iff (H : WeakTransform (complexify k) ψ)
    (hf : MemLp (complexify f) 2 volume) (i : Fin d) :
    WeakPartial k i f ↔ WeakTransform (complexify f) (partialSymbol i ψ) := by
  have he (u : 𝓢(Space d,ℂ)) :
      -(∫ x, (∂_{coordVec i} u) x * complexify k x) =
        ∫ x, 𝓕⁻ u x * partialSymbol i ψ x := by
    rw [H.inverse,← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [partialSymbol_inner,partialSymbol,partialSymbol]
    ring
  constructor
  · intro h
    refine ⟨hf.locallyIntegrable (by norm_num),partialSymbol_local _ H.right,fun u => ?_⟩
    rw [h,he,fourierInv_fourier_eq]
  · intro h u
    rw [h.inverse,he]

theorem partialSymbol_sq (i : Fin d) (ψ : Space d → ℂ) (x : Space d) :
    ‖partialSymbol i ψ x‖ₑ ^ (2:ℝ) =
      ENNReal.ofReal ((2*π)^2 * ‖x i‖^2) * ‖ψ x‖ₑ ^ (2:ℝ) := by
  rw [partialSymbol,eNorm_mul,ENNReal.rpow_two,ENNReal.rpow_two,mul_pow,
    ← ofReal_norm (2 * π * Complex.I * (x i : ℂ)),← ENNReal.ofReal_pow (norm_nonneg _),
    norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_pow]

theorem kinetic_sum (hm : Measurable ψ) :
    kineticEnergy ψ = ∑ i, power2 volume (partialSymbol i ψ) := by
  unfold power2
  rw [← lintegral_finsetSum _ (f := fun i x => ‖partialSymbol i ψ x‖ₑ ^ (2:ℝ))
    (fun i _ => (partialSymbol_meas i hm).eNorm.pow_const (2:ℝ))]
  refine lintegral_congr fun x => ?_
  rw [angular,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (partialSymbol_sq i ψ x).symm

end BJ2026
