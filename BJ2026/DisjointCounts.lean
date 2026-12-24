module

public import BJ2026.PoissonSpace
public import LevyIntegration.Law.CountLaw
public import Mathlib.Probability.Independence.Integration

/-!
# Products of compensated counts on disjoint sets of marks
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

def Separate (B : ι → MarkCell ξ) : Prop :=
  Pairwise (fun i j => Disjoint (B i).region (B j).region)

theorem Separate.indep (h : Separate B) :
    iIndepFun (fun i ω => ξ.N ω (B i).region) P := by
  let _ := ξ.isProbability
  let Y := ξ.counts (fun i => (B i).region)
  let m := fun i => poissonMeasure (ξ.intensity (B i).region).toNNReal
  have hm : Measurable Y := ξ.counts_measurable fun i => (B i).meas
  have hl : P.map Y = Measure.pi m :=
    ξ.counts_law (fun i => (B i).meas) h (fun i => (B i).positive) (fun i => (B i).finite)
  have hi : iIndepFun (fun i ω => Y ω i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => Y ω i)
      (fun i => ((measurable_pi_apply i).comp hm).aemeasurable)).mpr
    refine hl.trans (congrArg Measure.pi (funext fun i => ?_))
    have he := (measurePreserving_eval m i).map_eq
    rw [← hl,Measure.map_map (measurable_pi_apply i) hm] at he
    exact he.symm
  refine iIndepFun.congr (fun i => ?_)
    (hi.comp (γ := fun _ => ℝ≥0∞) (fun _ k => (k:ℝ≥0∞)) (fun _ => .of_discrete))
  filter_upwards [ξ.ae_nat_count (B i).meas (B i).positive (B i).finite] with ω hω
  obtain ⟨k,hk⟩ := hω
  simp [Y,counts,hk]

theorem Separate.product (h : Separate B) (F : ι → ℝ≥0∞ → ℝ)
    (hm : ∀ i, Measurable (F i)) :
    (∫ ω, ∏ i, F i (ξ.N ω (B i).region) ∂P) =
    ∏ i, ∫ ω, F i (ξ.N ω (B i).region) ∂P :=
  (h.indep.comp (γ := fun _ => ℝ) F hm).integral_fun_prod_eq_prod_integral fun i =>
    ((hm i).comp ((Measure.measurable_coe (B i).meas).comp ξ.measurable)).aestronglyMeasurable

def cellCounts (B : ι → MarkCell ξ) (ω : Ω) := ∏ i, (B i).count ω

theorem cellCounts_noise (B : ι → MarkCell ξ) :
    Measurable[noiseSigma ξ] (cellCounts B) := by
  have hn : Measurable[noiseSigma ξ] ξ.N := Measurable.of_comap_le le_rfl
  exact Finset.measurable_prod _ fun i _ =>
    ((Measure.measurable_coe (B i).meas).comp hn).ennreal_toReal.sub measurable_const

theorem Separate.square (h : Separate B) : MemLp (cellCounts B) 2 P := by
  have hm : Measurable (cellCounts B) :=
    (cellCounts_noise B).mono ξ.measurable.comap_le le_rfl
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
  let U := fun i ω => ENNReal.ofReal ((B i).count ω ^ 2)
  have hu : iIndepFun U P := h.indep.comp (γ := fun _ => ℝ≥0∞)
    (fun i z => ENNReal.ofReal ((z.toReal - (B i).rate)^2)) (by intro; fun_prop)
  have e (ω) : ENNReal.ofReal ((cellCounts B ω)^2) = ∏ i, U i ω := by
    rw [cellCounts,← Finset.prod_pow]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => sq_nonneg _
  simp_rw [e]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ U hu
    (fun i => ((B i).count_meas.pow_const 2).ennreal_ofReal)]
  refine lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top fun i _ => ?_)
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp
    (ξ.memLp_centeredCount (B i).meas (B i).positive (B i).finite).integrable_sq.2).ne

end BJ2026
