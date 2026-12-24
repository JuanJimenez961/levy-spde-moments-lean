module

public import BJ2026.PredictableDensity

/-!
# Localization of multiple integrals to a marked set

The symmetric kernel of the Cartesian power of a finite-intensity set
is in the closed span of the ordered boxes entirely inside that set.
This keeps the time bound when taking the Hilbert space closure.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open Equiv

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {t : ℝ≥0}

namespace MarkCell
variable (D : MarkCell ξ)

def cube (n : ℕ) := univ.pi (fun _ : Fin n => D.region)

theorem cube_meas (n : ℕ) : MeasurableSet (D.cube n) :=
  MeasurableSet.univ_pi fun _ => D.meas

theorem cube_mass (n : ℕ) :
    tensorMeasure ξ.intensity n (D.cube n) = (ξ.intensity D.region)^n := by
  rw [cube,tensorMeasure,Measure.pi_pi]
  simp

theorem cube_finite (n : ℕ) : tensorMeasure ξ.intensity n (D.cube n) ≠ ∞ := by
  rw [D.cube_mass]
  exact ENNReal.pow_ne_top D.finite

def powerKernel (n : ℕ) := indicatorConstLp 2 (D.cube_meas n) (D.cube_finite n) (1:ℝ)

theorem cube_invariant (σ : Perm (Fin n)) (x : Fin n → Mark d) :
    x ∘ σ ∈ D.cube n ↔ x ∈ D.cube n := by
  simp only [cube,Set.mem_pi,mem_univ,true_implies,Function.comp_apply]
  exact (σ.surjective.forall (p := fun i => x i ∈ D.region)).symm

theorem power_symmetric (n) : Symmetric (D.powerKernel n) := by
  intro σ
  apply Lp.ext
  have h : ⇑(D.powerKernel n) =ᵐ[tensorMeasure ξ.intensity n] (D.cube n).indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [permute_ae σ (D.powerKernel n),h,(tensor_reindex ξ.intensity σ).quasiMeasurePreserving.ae h]
    with x hx hy hz
  rw [hx,hz,hy]
  by_cases e : x ∈ D.cube n
  · rw [indicator_of_mem ((D.cube_invariant σ x).mpr e),indicator_of_mem e]
  · rw [indicator_of_notMem (mt (D.cube_invariant σ x).mp e),indicator_of_notMem e]

def localKernel (f : Tensor ξ.intensity n) :=
  ((Lp.memLp f).indicator (D.cube_meas n).nullMeasurableSet).toLp _

theorem local_ae (f : Tensor ξ.intensity n) :
    ⇑(D.localKernel f) =ᵐ[tensorMeasure ξ.intensity n] (D.cube n).indicator f :=
  MemLp.coeFn_toLp _

theorem local_sym {f : Tensor ξ.intensity n} (hf : Symmetric f) : Symmetric (D.localKernel f) := by
  intro σ
  apply Lp.ext
  have he := permute_ae σ f
  rw [hf σ] at he
  filter_upwards [permute_ae σ (D.localKernel f),D.local_ae f,he,
    (tensor_reindex ξ.intensity σ).quasiMeasurePreserving.ae (D.local_ae f)] with x hx hy hz h
  rw [hx,h,hy]
  by_cases e : x ∈ D.cube n
  · rw [indicator_of_mem ((D.cube_invariant σ x).mpr e),indicator_of_mem e,hz]
  · rw [indicator_of_notMem (mt (D.cube_invariant σ x).mp e),indicator_of_notMem e]

def cutBox (A : TimeBox ξ n) := A.cut (fun _ => D.region) (fun _ => D.meas)

theorem cut_subset (A : TimeBox ξ n) (i) : ((D.cutBox A).cell i).region ⊆ D.region :=
  inter_subset_left

theorem local_pair (f : Tensor ξ.intensity n) (A : TimeBox ξ n) :
    ⟪A.ordered,D.localKernel f⟫ = ⟪(D.cutBox A).ordered,f⟫ := by
  rw [TimeBox.ordered,TimeBox.ordered,L2.inner_indicatorConstLp_one,
    L2.inner_indicatorConstLp_one,integral_congr_ae (ae_restrict_of_ae (D.local_ae f)),
    integral_indicator (D.cube_meas n),Measure.restrict_restrict (D.cube_meas n),
    cutBox,TimeBox.cut_rect]
  rfl

theorem power_mem (n) :
    D.powerKernel n ∈ closedSpan (fun A : TimeBox ξ n => (D.cutBox A).kernel) := by
  apply closedSpan_test
  intro g hg
  have he : D.localKernel (sym g) = 0 := by
    apply symmetric_zero (D.local_sym (symmetric_sym g))
    intro A
    rw [D.local_pair,← inner_sym_sym,inner_sym (symmetric_sym _)]
    exact hg A
  rw [← inner_sym (D.power_symmetric n),powerKernel,L2.inner_indicatorConstLp_one]
  have h := D.local_ae (sym g)
  rw [he] at h
  rw [← integral_indicator (D.cube_meas n)]
  exact integral_eq_zero_of_ae (h.symm.trans (Lp.coeFn_zero ℝ 2 _))

theorem power_past (ht : ∀ a ∈ D.region, stamp a ≤ (t:ℝ)) (n : ℕ) :
    multiple ξ n (D.powerKernel n) ∈ pastSpan ξ t := by
  refine span_map (multiple ξ n) (Submodule.isClosed_topologicalClosure _)
    (fun A => ?_) (D.power_mem n)
  rw [multiple_box]
  exact past_generator fun i a h => ht a (D.cut_subset A i h)

end MarkCell

end BJ2026
