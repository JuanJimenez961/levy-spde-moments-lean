module

public import BJ2026.PlaneSlice
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial integration of continuous functions in three dimensions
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
abbrev Sphere3 := sphere (0 : Space 3) 1
def surface3 : Measure Sphere3 := (volume : Measure (Space 3)).toSphere
instance : IsFiniteMeasure surface3 := by unfold surface3; infer_instance


theorem surface3_total : surface3 univ = ENNReal.ofReal (4 * π) := by
  rw [surface3,Measure.toSphere_apply_univ]
  simp only [finrank_euclideanSpace_fin,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  push_cast
  congr 1
  ring

def shell (f : Space 3 → ℂ) (r : ℝ) := ∫ u, f (r • (u : Space 3)) ∂surface3

theorem radius_norm (x : Sphere3) (r : ℝ) : ‖r • (x : Space 3)‖ = |r| := by
  have hx : ‖(x : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [norm_smul,hx,mul_one,Real.norm_eq_abs]

theorem polar_integral {f : Space 3 → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0:ℝ), r^2 • shell f r := by
  let e := homeomorphUnitSphereProd (Space 3)
  let ν : Measure ({(0:Space 3)}ᶜ : Set (Space 3)) := volume.comap Subtype.val
  let H (z : Sphere3 × Ioi (0:ℝ)) := f ((z.2 : ℝ) • (z.1 : Space 3))
  have mp : MeasurePreserving e ν (surface3.prod (Measure.volumeIoiPow 2)) := by
    simpa only [finrank_euclideanSpace_fin,show (3:ℕ)-1 = 2 by decide,e,ν,surface3] using
      (volume : Measure (Space 3)).measurePreserving_homeomorphUnitSphereProd
  have he : H ∘ e = f ∘ Subtype.val := by
    funext x
    change f ((e.symm (e x)).1) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hi : Integrable H (surface3.prod (Measure.volumeIoiPow 2)) := by
    rw [← mp.integrable_comp_emb e.measurableEmbedding,he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hf.integrableOn
  have h := mp.integral_comp e.measurableEmbedding H
  change (∫ x, (H ∘ e) x ∂ν) = _ at h
  rw [he] at h
  change (∫ x, f x.val ∂volume.comap Subtype.val) = _ at h
  rw [integral_subtype_comap (measurableSet_singleton _).compl f,
    restrict_compl_singleton,integral_prod_symm _ hi] at h
  refine h.trans ?_
  change (∫ r : Ioi (0:ℝ), shell f r ∂Measure.volumeIoiPow 2) = _
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r^2).toNNReal • shell f r)]
  exact integral_congr_ae (ae_of_all _ fun r => by
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _) ])

theorem ball_integral {f : Space 3 → ℂ} (hf : Continuous f) (t : ℝ) :
    (∫ x in ball 0 t, f x) = ∫ r in Ioo (0:ℝ) t, r^2 • shell f r := by
  have hi : IntegrableOn f (ball 0 t) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space 3) t)).mono_set ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball,polar_integral ((integrable_indicator_iff measurableSet_ball).mpr hi),
    ← show (Iio t) ∩ (Ioi (0:ℝ)) = Ioo 0 t from by rw [inter_comm]; rfl,
    ← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h : r < t <;> simp [shell,indicator,radius_norm,abs_of_pos (mem_Ioi.mp hr),h]

theorem shell_continuous {f : Space 3 → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (shell f) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro r
    exact (hf.comp (show Continuous (fun x : Sphere3 => r • (x : Space 3)) by fun_prop)).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hb _
  · exact integrable_const _
  · exact ae_of_all _ fun u => hf.comp (show Continuous (fun r : ℝ => r • (u : Space 3)) by fun_prop)

theorem right_integral_deriv {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ r in (0:ℝ)..u, f r) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem polar_derivative {f : Space 3 → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x in ball 0 r, f x) (t^2 • shell f t) t := by
  have hc : Continuous (fun r => r^2 • shell f r) :=
    (continuous_id.pow 2).smul (shell_continuous hf hb)
  refine (right_integral_deriv hc t).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [ball_integral hf,intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo]

end BJ2026
