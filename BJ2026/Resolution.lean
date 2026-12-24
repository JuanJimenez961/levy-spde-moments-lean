module

public import BJ2026.Gram
public import BJ2026.Symmetrization
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Orthogonal series with factorial weights

One Hilbert space argument supplies the scalar and marked chaos
expansions. It distinguishes square summability from completeness
of the family of random variables under consideration.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {C : ℕ → Type*}

structure Resolution (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (C : ℕ → Type*) where
  u : ∀ n, C n → E n
  v : ∀ n, C n → F
  gram : ∀ n, Gram (u n) (v n) (factorialWeight n)
  orth : ∀ {n m}, n ≠ m → ∀ i j, ⟪v n i, v m j⟫ = 0

namespace Resolution
variable (R : Resolution E F C)
variable [∀ n, CompleteSpace (E n)] [CompleteSpace F]

def synth (n : ℕ) : E n →L[ℝ] F := (R.gram n).realize
def coeff (n : ℕ) : F →L[ℝ] E n := (R.gram n).flip.realize
def total := closedSpan (fun q : Σ n, C n => R.v q.1 q.2)

theorem synth_mem (n) (x : E n) : R.synth n x ∈ closedSpan (R.v n) :=
  (R.gram _).realize_mem x

theorem coeff_mem (n) (y : F) : R.coeff n y ∈ closedSpan (R.u n) :=
  (R.gram _).flip.realize_mem y

omit [∀ n, CompleteSpace (E n)] [CompleteSpace F] in
theorem total_gen (n) (i : C n) : R.v n i ∈ R.total :=
  generator_mem (fun q : Σ n, C n => R.v q.1 q.2) ⟨n,i⟩

omit [∀ n, CompleteSpace (E n)] [CompleteSpace F] in
theorem total_closed : IsClosed (R.total : Set F) :=
  Submodule.isClosed_topologicalClosure _

theorem synth_total (n) (x : E n) : R.synth n x ∈ R.total := by
  refine Submodule.topologicalClosure_minimal _ ?_ R.total_closed (R.synth_mem n x)
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact R.total_gen _ _)

omit [∀ n, CompleteSpace (E n)] [CompleteSpace F] in
theorem orthogonal_family :
    OrthogonalFamily ℝ (fun n => ↥(closedSpan (R.v n)))
      (fun n => (closedSpan (R.v n)).subtypeₗᵢ) :=
  fun _ _ h x y => span_orthogonal (R.orth h) x.property y.property

theorem adjoint {n} {x : E n} (hx : x ∈ closedSpan (R.u n)) (y : F) :
    ⟪R.synth n x,y⟫ = factorialWeight n * ⟪x,R.coeff n y⟫ :=
  (R.gram n).adjoint hx y

theorem coeff_synth {n} {x : E n} (hx : x ∈ closedSpan (R.u n)) :
    R.coeff n (R.synth n x) = x :=
  (R.gram n).reverse_realize hx

theorem coeff_other {n m} (h : n ≠ m) (x : E m) :
    R.coeff n (R.synth m x) = 0 :=
  (R.gram n).flip.realize_zero fun i =>
    span_orthogonal (R.orth h) (generator_mem (R.v n) i) (R.synth_mem m x)

theorem synth_norm_sq {n} {x : E n} (hx : x ∈ closedSpan (R.u n)) :
    ‖R.synth n x‖^2 = factorialWeight n * ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,R.adjoint hx,R.coeff_synth hx,real_inner_self_eq_norm_sq]

theorem bessel (y : F) : Summable (fun n => factorialWeight n * ‖R.coeff n y‖ ^ 2) := by
  refine summable_of_sum_le (c := ‖y‖ ^ 2)
    (fun n => mul_nonneg (factorialWeight_pos n).le (sq_nonneg _)) ?_
  intro s
  let X := fun n => R.synth n (R.coeff n y)
  have h : ‖∑ n ∈ s, X n‖^2 = ∑ n ∈ s, factorialWeight n * ‖R.coeff n y‖^2 := by
    have e : ‖∑ n ∈ s, X n‖^2 = ∑ n ∈ s, ‖X n‖^2 :=
      R.orthogonal_family.norm_sum (fun n => ⟨X n,R.synth_mem _ _⟩) s
    rw [e]
    exact Finset.sum_congr rfl fun n _ => R.synth_norm_sq (R.coeff_mem _ _)
  have e := sq_nonneg ‖(∑ n ∈ s, X n) - y‖
  rw [norm_sub_sq_real,h,sum_inner] at e
  have hi (n) : ⟪X n,y⟫ = factorialWeight n * ‖R.coeff n y‖^2 := by
    rw [show X n = R.synth n _ from rfl,R.adjoint (R.coeff_mem _ _),real_inner_self_eq_norm_sq]
  simp_rw [hi] at e
  linarith

variable {f g : ∀ n, E n}

theorem series (hf : ∀ n, f n ∈ closedSpan (R.u n))
    (hs : Summable (fun n => factorialWeight n * ‖f n‖ ^ 2)) :
    Summable (fun n => R.synth n (f n)) := by
  refine (R.orthogonal_family.summable_iff_norm_sq_summable
    (fun n => ⟨R.synth n (f n),R.synth_mem _ _⟩)).mpr ?_
  exact hs.congr fun n => (R.synth_norm_sq (hf n)).symm

theorem recover {y : F} (hf : ∀ n, f n ∈ closedSpan (R.u n))
    (hs : HasSum (fun n => R.synth n (f n)) y) (n : ℕ) : R.coeff n y = f n := by
  rw [← hs.tsum_eq,(R.coeff n).map_tsum hs.summable,tsum_eq_single n,R.coeff_synth (hf n)]
  exact fun j hj => R.coeff_other (Ne.symm hj) _

theorem total_of_series {y : F} (hs : HasSum (fun n => R.synth n (f n)) y) :
    y ∈ R.total :=
  R.total_closed.mem_of_tendsto hs (Eventually.of_forall fun _s =>
    R.total.sum_mem (fun i _ => R.synth_total i (f i)))

theorem expansion {y : F} (hy : y ∈ R.total) :
    HasSum (fun n => R.synth n (R.coeff n y)) y := by
  have hs := (R.series (fun n => R.coeff_mem n y) (R.bessel y)).hasSum
  let z := ∑' n, R.synth n (R.coeff n y)
  have h : y - z ∈ R.total := R.total.sub_mem hy (R.total_of_series hs)
  have he : ⟪y-z,y-z⟫ = 0 := by
    apply inner_zero_span _ h
    rintro ⟨n,i⟩
    have hi := generator_mem (R.u n) i
    have hi' : R.synth n (R.u n i) = R.v n i := (R.gram n).realize_generator i
    change ⟪R.v n i,y-z⟫ = 0
    rw [← hi',R.adjoint hi,map_sub,show R.coeff n z = R.coeff n y from
      R.recover (fun n => R.coeff_mem n y) hs n,sub_self,inner_zero_right,mul_zero]
  convert hs using 1
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

theorem pair_series {y : F} (hf : ∀ n, f n ∈ closedSpan (R.u n))
    (hs : HasSum (fun n => R.synth n (f n)) y) (z : F) :
    HasSum (fun n => factorialWeight n * ⟪f n,R.coeff n z⟫) ⟪y,z⟫ := by
  have h := (innerSL ℝ z).hasSum hs
  rw [real_inner_comm]
  convert h using 1
  · funext n
    rw [← R.adjoint (hf n),real_inner_comm]
    rfl
  · rfl

theorem pairing {y z : F} (hy : y ∈ R.total) :
    ⟪y,z⟫ = ∑' n, factorialWeight n * ⟪R.coeff n y,R.coeff n z⟫ :=
  (R.pair_series (fun n => R.coeff_mem n y) (R.expansion hy) z).tsum_eq.symm

theorem parseval {y : F} (hy : y ∈ R.total) :
    ‖y‖ ^ 2 = ∑' n, factorialWeight n * ‖R.coeff n y‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using (R.pairing (z := y) hy)

theorem synth_coeff {y : F} {n} (hy : y ∈ closedSpan (R.v n)) :
    R.synth n (R.coeff n y) = y := (R.gram n).realize_reverse hy

theorem coefficient_unique {x y : F} (hx : x ∈ R.total) (hy : y ∈ R.total)
    (he : ∀ n, R.coeff n x = R.coeff n y) : x = y := by
  have h := R.expansion hx
  simp_rw [he] at h
  exact h.unique (R.expansion hy)

end Resolution

end BJ2026
