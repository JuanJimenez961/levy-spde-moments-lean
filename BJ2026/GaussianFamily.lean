module

public import BJ2026.GaussianClosure
public import BJ2026.GaussianTests

/-!
# Joint Gaussianity of deterministic spatially colored Walsh integrals
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
open Submodule
variable {Ω ι T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Lp ℝ 2 P} {u : ι → Lp ℝ 2 P} {v : T → Lp ℝ 2 P}

variable {d : ℕ} {f : ST d → ℝ} {κ : Space d → ℝ}

abbrev FiniteBaseSet (d : ℕ) := {D : Set (ST d) // MeasurableSet D ∧ base d D ≠ ∞}

namespace GaussianWhite
variable (w : GaussianWhite d P)

def whiteCell (D : FiniteBaseSet d) : GaussianCell w where
  start := 0
  event := univ
  past := MeasurableSet.univ
  region := D.val ∩ {z | 0 < z.1}
  meas := D.property.1.inter (measurableSet_lt measurable_const measurable_fst)
  finite := ne_top_of_le_ne_top D.property.2 (measure_mono inter_subset_left)
  future := fun _ hz => hz.2

theorem gaussian_cells :
    IsGaussianProcess (fun D => ⇑(w.whiteCell D).output) P := by
  refine (w.gaussian.comp_right (fun D => (w.whiteCell D).region)).congr fun D => ?_
  have e := (w.whiteCell D).square.coeFn_toLp
  simpa only [Function.comp_def,GaussianCell.output,GaussianCell.integral,
    whiteCell,indicator_univ] using e.symm

def whiteMap : Lp ℝ 2 (base d) →L[ℝ] Lp ℝ 2 P := by
  let _ := w.probability
  exact w.integral.comp (Lp.compMeasurePreservingₗᵢ ℝ _ measurePreserving_fst).toContinuousLinearMap

theorem whiteMap_indicator (D : FiniteBaseSet d) (c : ℝ) :
    w.whiteMap (indicatorConstLp 2 D.property.1 D.property.2 c) = c • (w.whiteCell D).output := by
  let _ := w.probability
  let F := indicatorConstLp 2 D.property.1 D.property.2 c
  let U := w.whiteCell D
  have he : Lp.compMeasurePreserving _ measurePreserving_fst F = c • U.input := by
    apply Lp.ext
    have hF : ⇑F =ᵐ[base d] D.val.indicator (fun _ => c) := indicatorConstLp_coeFn
    have hU : ⇑U.input =ᵐ[(base d).prod P] (U.region ×ˢ U.event).indicator (fun _ => 1) :=
      indicatorConstLp_coeFn
    refine (Lp.coeFn_compMeasurePreserving _ measurePreserving_fst).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF,hU,
      Measure.quasiMeasurePreserving_fst.ae (base_positive d)] with z hf hu hz
    rw [Function.comp_apply,hf,Pi.smul_apply,hu]
    by_cases h : z.1 ∈ D.val <;> simp [U,whiteCell,h,hz]
  change w.integral (Lp.compMeasurePreserving _ measurePreserving_fst F) = c • U.output
  rw [he,map_smul,w.elementary]

theorem whiteMap_mem (F : Lp ℝ 2 (base d)) :
    w.whiteMap F ∈ closedSpan (fun D => (w.whiteCell D).output) := by
  let S := closedSpan (fun D => (w.whiteCell D).output)
  refine Lp.induction (by norm_num : (2:ℝ≥0∞) ≠ ∞) (fun Y => w.whiteMap Y ∈ S)
    ?_ ?_ ?_ F
  · intro c D hm hf
    let B : FiniteBaseSet d := ⟨D,hm,hf.ne⟩
    change w.whiteMap (indicatorConstLp 2 B.property.1 B.property.2 c) ∈ S
    rw [w.whiteMap_indicator]
    exact S.smul_mem _ (generator_mem _ B)
  · intro f g _ _ _ hf hg
    rw [map_add]
    exact S.add_mem hf hg
  exact (Submodule.isClosed_topologicalClosure _).preimage w.whiteMap.continuous

theorem whiteEval_eq (hf : MemLp f 2 (base d)) :
    w.whiteEval f = w.whiteMap (hf.toLp f) := by
  let _ := w.probability
  have hi : MemLp (deterministic f) 2 ((base d).prod P) :=
    hf.comp_measurePreserving measurePreserving_fst
  rw [whiteEval,w.walsh_eq hi]
  apply congrArg w.integral
  apply Lp.ext
  exact hi.coeFn_toLp.trans ((Lp.coeFn_compMeasurePreserving _ measurePreserving_fst).trans
    (Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp)).symm

theorem whiteEval_mem (f : ST d → ℝ) :
    w.whiteEval f ∈ closedSpan (fun D => (w.whiteCell D).output) := by
  let _ := w.probability
  by_cases h : MemLp (deterministic f) 2 ((base d).prod P)
  · have hf : MemLp f 2 (base d) := by
      obtain ⟨o,hm,hi⟩ := (h.aestronglyMeasurable.prodMk_right.and h.integrable_sq.prod_left_ae).exists
      exact (memLp_two_iff_integrable_sq hm).mpr hi
    rw [w.whiteEval_eq hf]
    exact w.whiteMap_mem _
  rw [whiteEval,walsh,dite_eq_right h]
  exact Submodule.zero_mem _

theorem whiteEval_gaussian :
    IsGaussianProcess (fun f => ⇑(w.whiteEval f)) P := by
  let _ := w.probability
  exact gaussian_process_of_mem w.gaussian_cells w.whiteEval_mem

theorem coloredEval_gaussian (κ : Space d → ℝ) :
    IsGaussianProcess (fun f => ⇑(w.coloredEval κ f)) P :=
  w.whiteEval_gaussian.comp_right (realSection κ)

end GaussianWhite

end BJ2026
