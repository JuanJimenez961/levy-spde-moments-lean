module

public import BJ2026.PairDirection

/-!
# The Dirichlet form under the relative and center coordinates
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

def pairLeft (A B : Fin d → PairSpace d → ℝ) (i : Fin d) (z : PairSpace d) :=
  halfRoot * A i (pairTransform d z) + (-halfRoot) * B i (pairTransform d z)

def pairRight (A B : Fin d → PairSpace d → ℝ) (i : Fin d) (z : PairSpace d) :=
  (-halfRoot) * A i (pairTransform d z) + (-halfRoot) * B i (pairTransform d z)

theorem PairH1.rotate (H : PairH1 K A B) :
    PairH1 (K ∘ pairTransform d) (pairLeft A B) (pairRight A B) := by
  let T := pairTransform d
  have hm := pairTransform_volume d
  have ht : Function.Involutive T := pairTransform_inv
  refine ⟨H.meas.comp hm.measurable,H.square.comp_measurePreserving hm,fun i => ?_,fun i => ?_,
    fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact ((measurable_const.mul (H.leftMeas i)).add
      (measurable_const.mul (H.rightMeas i))).comp hm.measurable
  · exact ((measurable_const.mul (H.leftMeas i)).add
      (measurable_const.mul (H.rightMeas i))).comp hm.measurable
  · exact (((H.left i).const_mul halfRoot).add
      ((H.right i).const_mul (-halfRoot))).comp_measurePreserving hm
  · exact (((H.left i).const_mul (-halfRoot)).add
      ((H.right i).const_mul (-halfRoot))).comp_measurePreserving hm
  · have h := (H.dx i).combine (H.dy i) H.square (H.left i) (H.right i) halfRoot (-halfRoot)
    have he : halfRoot • (coordVec i,(0:Space d)) + (-halfRoot) • ((0:Space d),coordVec i) =
        T (coordVec i,0) := by simp [T,pairTransform_apply,pairChange,Prod.smul_mk]
    rw [he] at h
    have h' := h.change T ht hm
    rw [show T (T (coordVec i,0)) = _ from ht _] at h'
    exact h'
  · have h := (H.dx i).combine (H.dy i) H.square (H.left i) (H.right i) (-halfRoot) (-halfRoot)
    have he : (-halfRoot) • (coordVec i,(0:Space d)) + (-halfRoot) • ((0:Space d),coordVec i) =
        T (0,coordVec i) := by simp [T,pairTransform_apply,pairChange,Prod.smul_mk]
    rw [he] at h
    have h' := h.change T ht hm
    rw [show T (T (0,coordVec i)) = _ from ht _] at h'
    exact h'

def pairGradSq (A B : Fin d → PairSpace d → ℝ) (z : PairSpace d) :=
  ∑ i, ((A i z)^2 + (B i z)^2)

theorem pairGradSq_rotate (A B : Fin d → PairSpace d → ℝ) (z : PairSpace d) :
    pairGradSq (pairLeft A B) (pairRight A B) z = pairGradSq A B (pairTransform d z) := by
  unfold pairGradSq
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pairLeft pairRight
  ring_nf
  rw [halfRoot_sq]
  ring

theorem pairGrad_integral (A B : Fin d → PairSpace d → ℝ) :
    (∫ z, pairGradSq (pairLeft A B) (pairRight A B) z) = ∫ z, pairGradSq A B z := by
  simp_rw [pairGradSq_rotate]
  exact (pairTransform_volume d).integral_comp
    (pairTransform d).toHomeomorph.measurableEmbedding _

theorem pairMass_rotate (K : PairSpace d → ℝ) :
    (∫ z, ((K ∘ pairTransform d) z)^2) = ∫ z, K z ^ 2 :=
  (pairTransform_volume d).integral_comp
    (pairTransform d).toHomeomorph.measurableEmbedding (fun z => K z ^ 2)

end BJ2026
