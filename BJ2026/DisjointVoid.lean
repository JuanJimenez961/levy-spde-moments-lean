module

public import BJ2026.DisjointCounts

/-!
# Testing disjoint products and homogeneous chaos against void events
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {ι : Type*} [Fintype ι] {B : ι → MarkCell ξ}
    {A : Fin n → MarkCell ξ}

namespace MarkCell

variable (C D : MarkCell ξ)

def outside : MarkCell ξ where
  start := C.start
  region := C.region \ D.region
  meas := C.meas.diff D.meas
  finite := ne_top_of_le_ne_top C.finite (measure_mono sdiff_subset)
  future := fun a ha => C.future a ha.1

theorem outside_empty {ω : Ω} (h : ω ∈ D.emptyEvent) :
    ξ.N ω (C.outside D).region = ξ.N ω C.region := by
  have e := measure_inter_add_sdiff (μ := ξ.N ω) C.region D.meas
  rw [measure_mono_null inter_subset_right (show ξ.N ω D.region = 0 from h),zero_add] at e
  exact e

theorem outside_mean :
    (∫ ω, (ξ.N ω (C.outside D).region).toReal - C.rate ∂P) =
      -(ξ.intensity (C.region ∩ D.region)).toReal := by
  let _ := ξ.isProbability
  let E := C.outside D
  have h : (∫ ω, ξ.centeredCount E.region ω ∂P) = 0 := by
    simpa using ξ.setIntegral_centeredCount 0 MeasurableSet.univ E.meas E.positive E.finite
  have he : (fun ω => (ξ.N ω (C.outside D).region).toReal - C.rate) =
      fun ω => E.count ω - (ξ.intensity (C.region ∩ D.region)).toReal := by
    funext ω
    rw [rate,count,centeredCount]
    have hr := measureReal_inter_add_sdiff D.meas C.finite
    simp only [measureReal_def] at hr
    rw [← hr,add_comm,← sub_sub]
    rfl
  rw [he,count,integral_sub (ξ.integrable_centeredCount E.meas E.positive E.finite)
    (integrable_const _),h,integral_const]
  simp

theorem pair_multiple (D : MarkCell ξ) (f : Tensor ξ.intensity n) :
    ⟪multiple ξ n f,D.voidVector⟫ = D.probZero * (-1:ℝ)^n * ⟪f,D.powerKernel n⟫ := by
  have hs : HasSum (fun j => ⟪multiple ξ n f,D.voidTerm j⟫) ⟪multiple ξ n f,D.voidVector⟫ :=
    (innerSL ℝ (multiple ξ n f)).hasSum D.void_expansion
  rw [← hs.tsum_eq,tsum_eq_single n]
  · rw [voidTerm,real_inner_smul_right,← multiple_sym f,
      multiple_isometry (symmetric_sym _) (D.power_symmetric n),real_inner_comm (D.powerKernel n) (sym f),
      inner_sym (D.power_symmetric n),real_inner_comm f]
    have hn := (factorialWeight_pos n).ne'
    field_simp
  · intro j hj
    rw [voidTerm,real_inner_smul_right,multiple_orthogonal (Ne.symm hj),mul_zero]

end MarkCell

theorem Separate.void_product (h : Separate B) (D : MarkCell ξ) :
    (∫ ω in D.emptyEvent, cellCounts B ω ∂P) =
      D.probZero * ∏ i, -(ξ.intensity ((B i).region ∩ D.region)).toReal := by
  classical
  let C : Option ι → MarkCell ξ := fun j => Option.elim j D (fun i => (B i).outside D)
  have hd : Separate C := by
    intro i j hne
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact disjoint_sdiff_right
    · exact disjoint_sdiff_left
    · exact (h (fun e => hne (congrArg some e))).mono sdiff_subset sdiff_subset
  let F : Option ι → ℝ≥0∞ → ℝ := fun j => Option.elim j (fun z => if z = 0 then 1 else 0)
    (fun i z => z.toReal - (B i).rate)
  have hf (j) : Measurable (F j) := by
    cases j
    · exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    · exact measurable_id.ennreal_toReal.sub measurable_const
  have e : D.emptyEvent.indicator (cellCounts B) =
      fun ω => ∏ j, F j (ξ.N ω (C j).region) := by
    funext ω
    rw [Fintype.prod_option]
    by_cases hω : ω ∈ D.emptyEvent
    · rw [indicator_of_mem hω]
      change cellCounts B ω = (if ξ.N ω D.region = 0 then (1:ℝ) else 0) * _
      rw [ite_eq_left (show ξ.N ω D.region = 0 from hω),one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      change (B i).count ω = (ξ.N ω ((B i).outside D).region).toReal - (B i).rate
      rw [(B i).outside_empty D hω]
      rfl
    · rw [indicator_of_notMem hω]
      change 0 = (if ξ.N ω D.region = 0 then (1:ℝ) else 0) * _
      rw [ite_eq_right (show ξ.N ω D.region ≠ 0 from hω),zero_mul]
  rw [← integral_indicator D.empty_meas,e,hd.product F hf,Fintype.prod_option]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => (B i).outside_mean D)
  have hg : (fun ω => F none (ξ.N ω (C none).region)) =
      D.emptyEvent.indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases h₀ : ξ.N ω D.region = 0 <;> simp [F,C,indicator,MarkCell.emptyEvent,h₀]
  rw [hg,integral_indicator D.empty_meas,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,D.empty_probability]

end BJ2026
