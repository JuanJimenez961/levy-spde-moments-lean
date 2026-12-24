module

public import BJ2026.CovarianceScaling
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Orthogonal coordinates for the two-particle variational problem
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


abbrev PairSpace (d : ℕ) := Space d × Space d

def halfRoot : ℝ := (Real.sqrt 2)⁻¹

theorem halfRoot_sq : halfRoot ^ 2 = 1/2 := by
  rw [halfRoot,inv_pow,Real.sq_sqrt (by norm_num),one_div]

theorem halfRoot_mul : halfRoot * (2*halfRoot) = 1 := by
  linarith [halfRoot_sq]

/-- Relative coordinate and the negative of the center coordinate.
The reflection of the center coordinate makes this map an involution. -/
def pairChange (p : PairSpace d) : PairSpace d :=
  (halfRoot • (p.1 - p.2),halfRoot • (-p.1 - p.2))

theorem pairChange_inv (p : PairSpace d) : pairChange (pairChange p) = p := by
  have he (x : Space d) : halfRoot • (halfRoot • x + halfRoot • x) = x := by
    rw [← add_smul,smul_smul,← two_mul,halfRoot_mul,one_smul]
  apply Prod.ext
  · change halfRoot • (halfRoot • (p.1-p.2) - halfRoot • (-p.1-p.2)) = p.1
    rw [smul_sub _ p.1 p.2,smul_sub _ (-p.1) p.2,smul_neg,show halfRoot • p.1 - halfRoot • p.2 -
      (-(halfRoot • p.1) - halfRoot • p.2) = halfRoot • p.1 + halfRoot • p.1 by abel]
    exact he _
  · change halfRoot • (-(halfRoot • (p.1-p.2)) - halfRoot • (-p.1-p.2)) = p.2
    rw [smul_sub _ p.1 p.2,smul_sub _ (-p.1) p.2,smul_neg,show -(halfRoot • p.1 - halfRoot • p.2) -
      (-(halfRoot • p.1) - halfRoot • p.2) = halfRoot • p.2 + halfRoot • p.2 by abel]
    exact he _

def pairTransform (d : ℕ) : PairSpace d ≃L[ℝ] PairSpace d :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := pairChange
    invFun := pairChange
    left_inv := pairChange_inv
    right_inv := pairChange_inv
    map_add' := by
      intro x y
      simp only [pairChange,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,smul_sub,smul_add,smul_neg]
      congr 1 <;> abel
    map_smul' := by
      intro c x
      change pairChange (c • x) = c • pairChange x
      simp only [pairChange,Prod.smul_fst,Prod.smul_snd,← smul_neg,← smul_sub,
        smul_comm halfRoot c,Prod.smul_mk]
  }

theorem pairTransform_apply (p : PairSpace d) : pairTransform d p = pairChange p := rfl

theorem pairTransform_inv (p : PairSpace d) : pairTransform d (pairTransform d p) = p :=
  pairChange_inv p

theorem pairTransform_diff (p : PairSpace d) :
    (pairTransform d p).1 - (pairTransform d p).2 = Real.sqrt 2 • p.1 := by
  rw [pairTransform_apply,pairChange,← smul_sub,show p.1 - p.2 - (-p.1 - p.2) =
    p.1 + p.1 by abel,← two_smul ℝ,smul_smul]
  have h : halfRoot * 2 = Real.sqrt 2 := by
    rw [halfRoot,inv_mul_eq_div]
    apply (div_eq_iff (by positivity)).mpr
    rw [← sq,Real.sq_sqrt (by norm_num)]
  rw [h]

theorem pairTransform_volume (d : ℕ) : MeasurePreserving (pairTransform d) volume volume := by
  let T : PairSpace d →ₗ[ℝ] PairSpace d := (pairTransform d).toLinearEquiv.toLinearMap
  have ht : T.comp T = LinearMap.id := LinearMap.ext (pairTransform_inv (d := d))
  have hd : LinearMap.det T ^ 2 = 1 := by
    rw [sq,← LinearMap.det_comp,ht,LinearMap.det_id]
  have ha : |LinearMap.det T| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hd,one_pow])
  refine ⟨(pairTransform d).continuous.measurable,?_⟩
  change Measure.map T volume = volume
  rw [Measure.volume_eq_prod,Measure.map_linearMap_addHaar_eq_smul_addHaar _
    (show LinearMap.det T ≠ 0 by intro h; simp [h] at ha),abs_inv,ha,inv_one,ENNReal.ofReal_one,one_smul]

end BJ2026
