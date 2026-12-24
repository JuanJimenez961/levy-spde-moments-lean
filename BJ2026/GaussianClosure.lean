module

public import BJ2026.Gram
public import BJ2026.Splitting
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Closed linear spans of Gaussian processes in L²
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

theorem gaussian_span (hu : IsGaussianProcess (fun i => ⇑(u i)) P)
    (hx : X ∈ span ℝ (range u)) : HasGaussianLaw (⇑X) P := by
  obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ((hu.smul a).hasGaussianLaw_fun_sum (I := a.support)).congr ?_
  unfold Finsupp.sum
  refine EventuallyEq.symm ((Lp.coeFn_finsetSum _ _).trans ?_)
  filter_upwards [(ae_ball_iff a.support.countable_toSet).mpr (fun i _ => Lp.coeFn_smul (a i) (u i))] with o ho
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i hi => ho i hi)

variable [IsProbabilityMeasure P]

theorem continuous_L2_mean : Continuous (fun Y : Lp ℝ 2 P => ∫ o, Y o ∂P) := by
  let u := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1:ℝ)
  have he (Y : Lp ℝ 2 P) : ⟪u,Y⟫ = ∫ o, Y o ∂P := by
    rw [show u = _ from rfl,L2.inner_indicatorConstLp_one,setIntegral_univ]
  simp_rw [← he]
  exact continuous_const.inner continuous_id

theorem continuous_L2_var : Continuous (fun Y : Lp ℝ 2 P => variance Y P) := by
  have he (Y : Lp ℝ 2 P) : variance Y P = ⟪Y,Y⟫ - (∫ o, Y o ∂P)^2 := by
    rw [variance_eq_sub (Lp.memLp Y),L2.inner_def]
    simp only [Pi.pow_apply,Real.inner_apply,sq]
  simp_rw [he]
  exact (continuous_id.inner continuous_id).sub (continuous_L2_mean.pow 2)

theorem gaussian_limit {V : ℕ → Lp ℝ 2 P} (hv : ∀ n, HasGaussianLaw (⇑(V n)) P)
    (hl : Tendsto V atTop (𝓝 X)) : HasGaussianLaw (⇑X) P := by
  obtain ⟨j,hj,he⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' V X).mp hl)).exists_seq_tendsto_ae
  have hm (Y : Lp ℝ 2 P) := (Lp.memLp Y).aemeasurable
  have heq : P.map (⇑X) = gaussianReal (∫ o, X o ∂P) (variance X P).toNNReal := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_phase (hm X),charFun_gaussianReal]
    have ha := phase_limit (X := fun i => ⇑(V (j i))) (fun i => hm _) he t
    have h (n : ℕ) : (∫ o, LevyIntegration.phase t (V (j n) o) ∂P) =
        Complex.exp (↑t * ↑(∫ o, V (j n) o ∂P) * Complex.I -
          ↑((variance (V (j n)) P).toNNReal : ℝ) * ↑t ^ 2 / 2) := by
      rw [← charFun_phase (hm _),(hv _).map_eq_gaussianReal,charFun_gaussianReal]
    simp_rw [h] at ha
    have hc : Continuous (fun Y : Lp ℝ 2 P => Complex.exp (↑t * ↑(∫ o, Y o ∂P) * Complex.I -
        ↑((variance Y P).toNNReal : ℝ) * ↑t ^ 2 / 2)) := by
      have hm : Continuous (fun Y : Lp ℝ 2 P => ∫ o, Y o ∂P) := continuous_L2_mean
      have hv : Continuous (fun Y : Lp ℝ 2 P => variance Y P) := continuous_L2_var
      fun_prop
    exact tendsto_nhds_unique ha ((hc.tendsto _).comp (hl.comp hj.tendsto_atTop))
  exact ⟨hm X,by rw [heq]; infer_instance⟩

theorem gaussian_closedSpan (hu : IsGaussianProcess (fun i => ⇑(u i)) P)
    (hx : X ∈ closedSpan u) : HasGaussianLaw (⇑X) P := by
  obtain ⟨V,hv,hl⟩ := mem_closure_iff_seq_limit.mp
    (show X ∈ closure (↑(span ℝ (range u)) : Set (Lp ℝ 2 P)) from hx)
  exact gaussian_limit (fun i => gaussian_span hu (hv i)) hl

theorem finite_form {J : Type*} [Fintype J] (L : StrongDual ℝ (J → ℝ)) :
    ∃ c : J → ℝ, ∀ y, L y = ∑ i, c i • (y i : ℝ) := by
  classical
  refine ⟨fun i => L (Pi.single i 1),fun y => ?_⟩
  have he : (∑ i, y i • (Pi.single i 1 : J → ℝ)) = y := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg L he.symm).trans (by simp [map_sum,smul_eq_mul,mul_comm])

theorem gaussian_process_of_mem (hu : IsGaussianProcess (fun i => ⇑(u i)) P)
    (hv : ∀ t, v t ∈ closedSpan u) : IsGaussianProcess (fun t => ⇑(v t)) P := by
  classical
  constructor
  intro I
  let V : Ω → I → ℝ := fun o i => v i.val o
  have hm : Measurable V := Measurable.of_eval fun i =>
    (Lp.stronglyMeasurable (v i.val)).measurable
  change HasGaussianLaw V P
  refine ⟨hm.aemeasurable,⟨fun L => ?_⟩⟩
  obtain ⟨c,hc⟩ := finite_form L
  let Y := ∑ i : I, c i • v i.val
  have hy : Y ∈ closedSpan u :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i.val)
  have hl : HasGaussianLaw (L ∘ V) P := by
    refine (gaussian_closedSpan hu hy).congr ((Lp.coeFn_finsetSum _ _).trans ?_)
    filter_upwards [ae_all_iff.mpr (fun i : I => Lp.coeFn_smul (c i) (v i.val))] with o ho
    rw [Finset.sum_apply,Function.comp_apply,hc]
    exact Finset.sum_congr rfl fun i _ => ho i
  rw [Measure.map_map L.continuous.measurable hm,integral_map hm.aemeasurable
    L.continuous.aestronglyMeasurable,variance_map L.continuous.aemeasurable hm.aemeasurable]
  exact hl.map_eq_gaussianReal

end BJ2026
