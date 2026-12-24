module

public import BJ2026.BallVolumes

/-!
# Splitting a Euclidean integral along one coordinate
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped RealInnerProductSpace ComplexConjugate Topology Real
variable {d n : ℕ} {t s a b r : ℝ} {f g : ℝ → ℂ} {φ : 𝓢(Space d,ℂ)}
  {x : Space d} {u : Space d → ℂ} {k : Space d → ℝ}

def axisSplit (d : ℕ) : Space (d+1) ≃ᵐ (ℝ × Space d) :=
  ((MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

theorem axisSplit_mp (d : ℕ) : MeasurePreserving (axisSplit d) volume volume := by
  have h : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm _)
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d+1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0)).trans h

theorem axisSplit_first (x : Space (d+1)) : (axisSplit d x).1 = x 0 := rfl

theorem axisSplit_norm (x : Space (d+1)) : ‖x‖^2 = (axisSplit d x).1^2 + ‖(axisSplit d x).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq,axisSplit_first]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem axisSplit_axis (s : ℝ) (y : Space d) :
    (axisSplit d).symm (s,y) 0 = s := by rw [← axisSplit_first,MeasurableEquiv.apply_symm_apply]

theorem axisSplit_inv_norm (s : ℝ) (y : Space d) :
    ‖(axisSplit d).symm (s,y)‖^2 = s^2+‖y‖^2 := by
  rw [axisSplit_norm,MeasurableEquiv.apply_symm_apply]

theorem axisSplit_integral {f : Space (d+1) → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ s : ℝ, ∫ y : Space d, f ((axisSplit d).symm (s,y)) := by
  have hp := (axisSplit_mp d).symm (axisSplit d)
  have hi := (hp.integrable_comp_emb (axisSplit d).symm.measurableEmbedding).mpr hf
  simp only [Function.comp_def,Measure.volume_eq_prod] at hi
  rw [← hp.integral_comp (axisSplit d).symm.measurableEmbedding,Measure.volume_eq_prod,integral_prod _ hi]

theorem axisSplit_ball (ht : 0 < t) (s : ℝ) (y : Space d) :
    (axisSplit d).symm (s,y) ∈ ball 0 t ↔ s^2 + ‖y‖^2 < t^2 := by
  rw [← axisSplit_inv_norm,sq_lt_sq,abs_of_nonneg (norm_nonneg _),abs_of_pos ht,
    mem_ball_zero_iff]


theorem axisSplit_succ (s : ℝ) (y : Space d) (i : Fin d) :
    (axisSplit d).symm (s,y) i.succ = y i := by
  have he (z : Space (d+1)) : (axisSplit d z).2 i = z i.succ := rfl
  rw [← he,MeasurableEquiv.apply_symm_apply]

end BJ2026
