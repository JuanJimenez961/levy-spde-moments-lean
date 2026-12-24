module

public import LevyIntegration.Variance.Extension
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import LevyIntegration.Noise

/-!
# Extension of an isometry specified on generators

The generators need not be linearly independent. Equality of Gram
matrices makes their linear relation single valued. The map on the
closed span is extended by zero on its orthogonal complement.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open Submodule
variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev closedSpan (u : ι → E) := (span ℝ (range u)).topologicalClosure

theorem generator_mem (u : ι → E) (i : ι) : u i ∈ closedSpan u :=
  (span ℝ (range u)).le_topologicalClosure (subset_span (mem_range_self i))

theorem closedSpan_induction {u : ι → E} {p : E → Prop}
    (hm : ∀ i, p (u i)) (hz : p 0) (ha : ∀ x y, p x → p y → p (x+y))
    (hs : ∀ (r : ℝ) x, p x → p (r • x)) (hc : IsClosed {x | p x})
    {x : E} (hx : x ∈ closedSpan u) : p x := by
  refine (closure_minimal (t := {x | p x}) ?_ hc) hx
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact hm i
  | zero => exact hz
  | add x y _ _ h k => exact ha x y h k
  | smul r x _ h => exact hs r x h

structure Gram (u : ι → E) (v : ι → F) (c : ℝ) : Prop where
  pos : 0 < c
  inner : ∀ i j, ⟪v i,v j⟫ = c * ⟪u i,u j⟫

namespace Gram
variable {u : ι → E} {v : ι → F} {c : ℝ} (G : Gram u v c)

def graph (u : ι → E) (v : ι → F) := span ℝ (range fun i => (u i,v i))

theorem gen (u : ι → E) (v : ι → F) (i : ι) : (u i,v i) ∈ graph u v :=
  subset_span (mem_range_self (f := fun i => (u i,v i)) i)

theorem total (v : ι → F) {x : E} (hx : x ∈ span ℝ (range u)) :
    ∃ y, (x,y) ∈ graph u v := by
  induction hx using span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact ⟨v i,gen u v i⟩
  | zero => exact ⟨0,(graph u v).zero_mem⟩
  | add x y _ _ a b =>
    obtain ⟨z,hz⟩ := a
    obtain ⟨w,hw⟩ := b
    exact ⟨z+w,(graph u v).add_mem hz hw⟩
  | smul r x _ a =>
    obtain ⟨z,hz⟩ := a
    exact ⟨r • z,(graph u v).smul_mem r hz⟩

include G

theorem graph_inner {x y : E × F} (hx : x ∈ graph u v) (hy : y ∈ graph u v) :
    ⟪x.2,y.2⟫ = c * ⟪x.1,y.1⟫ := by
  induction hx,hy using span_induction₂ with
  | mem_mem x y a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    exact G.inner i j
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => simp only [Prod.snd_add,Prod.fst_add,inner_add_left,a,b,mul_add]
  | add_right _ _ _ _ _ _ a b => simp only [Prod.snd_add,Prod.fst_add,inner_add_right,a,b,mul_add]
  | smul_left _ _ _ _ _ a => simp only [Prod.smul_snd,Prod.smul_fst,real_inner_smul_left,a]; ring
  | smul_right _ _ _ _ _ a => simp only [Prod.smul_snd,Prod.smul_fst,real_inner_smul_right,a]; ring

theorem graph_unique {x : E} {y z : F} (hy : (x,y) ∈ graph u v) (hz : (x,z) ∈ graph u v) :
    y = z := by
  have h := (graph u v).sub_mem hy hz
  have e := G.graph_inner h h
  simpa [sub_eq_zero] using e

def linear : span ℝ (range u) →ₗ[ℝ] F where
  toFun x := (total v x.property).choose
  map_add' x y := G.graph_unique (total v (x+y).property).choose_spec
    ((graph u v).add_mem (total v x.property).choose_spec (total v y.property).choose_spec)
  map_smul' r x := G.graph_unique (total v (r • x).property).choose_spec
    ((graph u v).smul_mem r (total v x.property).choose_spec)

theorem linear_norm (x : span ℝ (range u)) : ‖G.linear x‖ = Real.sqrt c * ‖x‖ := by
  have h : (x.val,G.linear x) ∈ graph u v := (total v x.property).choose_spec
  have e := G.graph_inner h h
  simp only [real_inner_self_eq_norm_sq] at e
  change ‖G.linear x‖^2 = c * ‖x‖^2 at e
  rw [← Real.sqrt_sq (norm_nonneg (G.linear x)),e,Real.sqrt_mul G.pos.le,
    Real.sqrt_sq (norm_nonneg x)]

def bounded := G.linear.mkContinuous (Real.sqrt c) (fun x => (G.linear_norm x).le)

variable [CompleteSpace E] [CompleteSpace F]

def realize : E →L[ℝ] F :=
  (extendIntegral G.bounded).comp (closedSpan u).orthogonalProjectionOnto

theorem realize_generator (i : ι) : G.realize (u i) = v i := by
  have hi : u i ∈ span ℝ (range u) := subset_span (mem_range_self i)
  let x : span ℝ (range u) := ⟨_,hi⟩
  let y : closedSpan u := ⟨x,(span ℝ (range u)).le_topologicalClosure hi⟩
  change extendIntegral G.bounded ((closedSpan u).orthogonalProjectionOnto (y:E)) = _
  rw [orthogonalProjectionOnto_mem_subspace_eq_self]
  unfold y
  rw [extendIntegral_apply G.bounded x]
  exact G.graph_unique (total v hi).choose_spec (gen u v i)

end Gram

theorem inner_zero_span {u : ι → E} {x y : E} (h : ∀ i, ⟪u i, y⟫ = 0)
    (hx : x ∈ closedSpan u) : ⟪x,y⟫ = 0 := by
  apply closedSpan_induction (p := fun z => ⟪z,y⟫ = 0) h _ _ _ _ hx
  · simp
  · intro a b ha hb; rw [inner_add_left,ha,hb,add_zero]
  · intro r a ha; rw [real_inner_smul_left,ha,mul_zero]
  · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

theorem span_orthogonal {ι' : Type*} {u : ι → E} {v : ι' → E} {x y : E}
    (h : ∀ i j, ⟪u i,v j⟫ = 0) (hx : x ∈ closedSpan u) (hy : y ∈ closedSpan v) :
    ⟪x,y⟫ = 0 := by
  refine inner_zero_span (fun i => ?_) hx
  rw [real_inner_comm]
  exact inner_zero_span (fun j => (real_inner_comm _ _).trans (h i j)) hy

theorem closedSpan_test [CompleteSpace E] {u : ι → E} {x : E}
    (h : ∀ y, (∀ i, ⟪u i,y⟫ = 0) → ⟪x,y⟫ = 0) : x ∈ closedSpan u := by
  rw [closedSpan,← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal' _ _).mpr fun y hy => h y fun i =>
    (Submodule.mem_orthogonal _ _).mp hy _ (subset_span (mem_range_self i))

theorem span_map {u : ι → E} (T : E →L[ℝ] F) {U : Submodule ℝ F}
    (hc : IsClosed (U : Set F)) (h : ∀ i, T (u i) ∈ U)
    {x : E} (hx : x ∈ closedSpan u) : T x ∈ U := by
  apply closedSpan_induction (p := fun z => T z ∈ U) h _ _ _ _ hx
  · simp
  · intro a b ha hb; rw [map_add]; exact U.add_mem ha hb
  · intro r a ha; rw [map_smul]; exact U.smul_mem r ha
  · exact hc.preimage T.continuous

namespace Gram
variable {u : ι → E} {v : ι → F} {c : ℝ} (G : Gram u v c)
variable [CompleteSpace E] [CompleteSpace F]

theorem realize_mem (x : E) : G.realize x ∈ closedSpan v := by
  let y := (closedSpan u).orthogonalProjectionOnto x
  have h := span_map G.realize (span ℝ (range v)).isClosed_topologicalClosure
    (fun i => by rw [G.realize_generator]; exact generator_mem _ _) y.property
  change extendIntegral G.bounded ((closedSpan u).orthogonalProjectionOnto (y:E)) ∈ _ at h
  rw [orthogonalProjectionOnto_mem_subspace_eq_self] at h
  exact h

theorem realize_norm {x : E} (hx : x ∈ closedSpan u) :
    ‖G.realize x‖ = Real.sqrt c * ‖x‖ := by
  let y : closedSpan u := ⟨x,hx⟩
  change ‖extendIntegral G.bounded ((closedSpan u).orthogonalProjectionOnto (y:E))‖ = _
  rw [orthogonalProjectionOnto_mem_subspace_eq_self]
  exact norm_extendIntegral G.bounded G.linear_norm y

theorem realize_inner {x y : E} (hx : x ∈ closedSpan u) (hy : y ∈ closedSpan u) :
    ⟪G.realize x,G.realize y⟫ = c * ⟪x,y⟫ := by
  have norm (z : E) (hz : z ∈ closedSpan u) : ‖G.realize z‖^2 = c * ‖z‖^2 := by
    rw [G.realize_norm hz,mul_pow,Real.sq_sqrt G.pos.le]
  have e := norm _ ((closedSpan u).sub_mem hx hy)
  rw [map_sub,norm_sub_sq_real,norm_sub_sq_real,norm x hx,norm y hy] at e
  linarith

end Gram

namespace Gram
variable {u : ι → E} {v : ι → F} {c : ℝ} (G : Gram u v c)
include G

theorem flip : Gram v u c⁻¹ :=
  ⟨inv_pos.mpr G.pos,fun i j => by rw [G.inner,inv_mul_cancel_left₀ G.pos.ne']⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem reverse_realize {x : E} (hx : x ∈ closedSpan u) :
    G.flip.realize (G.realize x) = x := by
  apply closedSpan_induction (p := fun z => G.flip.realize (G.realize z) = z) _ _ _ _ _ hx
  · intro i; rw [G.realize_generator,G.flip.realize_generator]
  · simp
  · intro a b ha hb; rw [map_add,map_add,ha,hb]
  · intro r a ha; rw [map_smul,map_smul,ha]
  · exact isClosed_eq (G.flip.realize.continuous.comp G.realize.continuous) continuous_id

theorem realize_reverse {y : F} (hy : y ∈ closedSpan v) :
    G.realize (G.flip.realize y) = y := by
  apply closedSpan_induction (p := fun z => G.realize (G.flip.realize z) = z) _ _ _ _ _ hy
  · intro i; rw [G.flip.realize_generator,G.realize_generator]
  · simp
  · intro a b ha hb; rw [map_add,map_add,ha,hb]
  · intro r a ha; rw [map_smul,map_smul,ha]
  · exact isClosed_eq (G.realize.continuous.comp G.flip.realize.continuous) continuous_id

theorem realize_project (x : E) : G.realize ((closedSpan u).starProjection x) = G.realize x := by
  let y := (closedSpan u).orthogonalProjectionOnto x
  change extendIntegral G.bounded ((closedSpan u).orthogonalProjectionOnto (y:E)) = _
  rw [orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

theorem adjoint {x : E} (hx : x ∈ closedSpan u) (y : F) :
    ⟪G.realize x,y⟫ = c * ⟪x,G.flip.realize y⟫ := by
  let K := closedSpan v
  have hp : K.starProjection y ∈ K := (K.orthogonalProjectionOnto y).property
  have ho := (Submodule.mem_orthogonal K _).mp
    (Submodule.sub_starProjection_mem_orthogonal y) _ (G.realize_mem x)
  rw [inner_sub_right,sub_eq_zero] at ho
  rw [ho,← G.realize_reverse hp,G.realize_inner hx (G.flip.realize_mem _),G.flip.realize_project]

theorem realize_zero {x : E} (hx : ∀ i, ⟪u i,x⟫ = 0) : G.realize x = 0 := by
  have h : x - 0 ∈ (closedSpan u)ᗮ := by
    rw [sub_zero]
    exact (Submodule.mem_orthogonal _ _).mpr fun _ hz => inner_zero_span hx hz
  rw [← G.realize_project x,Submodule.eq_starProjection_of_mem_orthogonal
    ((closedSpan u).zero_mem) h,map_zero]

end Gram

end BJ2026
