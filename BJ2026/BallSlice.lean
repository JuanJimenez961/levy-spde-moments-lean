module

public import BJ2026.PolarThree

/-!
# Cross sections of the three-dimensional ball
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}

open Metric
open scoped Topology

def split3 : Space 3 ≃ᵐ (ℝ × Space 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem split3_mp : MeasurePreserving split3 volume volume := by
  have h : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _)
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans h

theorem split3_first (x : Space 3) : (split3 x).1 = x 0 := rfl

theorem split3_norm (x : Space 3) : ‖x‖^2 = (split3 x).1^2 + ‖(split3 x).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq,split3_first]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem split3_axis (s : ℝ) (y : Space 2) :
    split3.symm (s,y) 0 = s := by rw [← split3_first,MeasurableEquiv.apply_symm_apply]

theorem split3_inv_norm (s : ℝ) (y : Space 2) :
    ‖split3.symm (s,y)‖^2 = s^2+‖y‖^2 := by
  rw [split3_norm,MeasurableEquiv.apply_symm_apply]

theorem split3_integral {f : Space 3 → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ s : ℝ, ∫ y : Space 2, f (split3.symm (s,y)) := by
  have hp := split3_mp.symm split3
  have hi := (hp.integrable_comp_emb split3.symm.measurableEmbedding).mpr hf
  simp only [Function.comp_def,Measure.volume_eq_prod] at hi
  rw [← hp.integral_comp split3.symm.measurableEmbedding,Measure.volume_eq_prod,integral_prod _ hi]

theorem disk_iff (ht : 0 < t) (s : ℝ) (y : Space 2) :
    split3.symm (s,y) ∈ ball 0 t ↔ s^2 + ‖y‖^2 < t^2 := by
  rw [← split3_inv_norm,sq_lt_sq,abs_of_nonneg (norm_nonneg _),abs_of_pos ht,
    mem_ball_zero_iff]

theorem disk_integral (ht : 0 < t) (f : ℝ → ℂ) (s : ℝ) :
    (∫ y : Space 2, (ball 0 t).indicator (fun x : Space 3 => f (x 0)) (split3.symm (s,y))) =
      (Ioo (-t) t).indicator (fun r => ((t^2-r^2)*π : ℝ) • f r) s := by
  by_cases hs : s ∈ Ioo (-t) t
  · have hp : 0 < t^2 - s^2 :=
      sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos ht,abs_lt]))
    have he (y : Space 2) : split3.symm (s,y) ∈ ball 0 t ↔ y ∈ ball 0 √(t^2-s^2) := by
      rw [disk_iff ht,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _)]
      exact ⟨fun h => by linarith,fun h => by linarith⟩
    rw [indicator_of_mem hs]
    have hi (y : Space 2) : (ball 0 t).indicator (fun x : Space 3 => f (x 0))
        (split3.symm (s,y)) = (ball 0 √(t^2-s^2)).indicator (fun _ => f s) y := by
      by_cases h : y ∈ ball 0 √(t^2-s^2)
      · rw [indicator_of_mem ((he y).mpr h),indicator_of_mem h,split3_axis]
      · rw [indicator_of_notMem (mt (he y).mp h),indicator_of_notMem h]
    simp_rw [hi]
    rw [integral_indicator measurableSet_ball,setIntegral_const,Measure.real,
      EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal Real.pi_pos.le,
      Real.sq_sqrt hp.le]
  · have hb : t^2 ≤ s^2 := le_of_not_gt (fun h => hs
      (abs_lt.mp (by simpa only [abs_of_pos ht] using sq_lt_sq.mp h)))
    have he (y : Space 2) : split3.symm (s,y) ∉ ball 0 t :=
      mt (disk_iff ht _ _).mp (by linarith [sq_nonneg ‖y‖])
    simp [indicator,he,hs]

theorem disk_slice (ht : 0 < t) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ x : Space 3 in ball 0 t, f (x 0)) = ∫ s in -t..t, ((t^2-s^2)*π : ℝ) • f s := by
  have hc : Continuous (fun x : Space 3 => f (x 0)) := by fun_prop
  have hi : IntegrableOn (fun x : Space 3 => f (x 0)) (ball 0 t) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball,split3_integral
    ((integrable_indicator_iff measurableSet_ball).mpr hi)]
  simp_rw [disk_integral ht f]
  rw [integral_indicator measurableSet_Ioo,intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

end BJ2026
