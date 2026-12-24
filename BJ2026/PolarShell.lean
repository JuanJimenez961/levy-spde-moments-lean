module

public import BJ2026.AxisBall

/-!
# Spherical differentiation in arbitrary positive dimension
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

abbrev SphereD (d : ℕ) := sphere (0 : Space d) 1
def unitSurface (d : ℕ) : Measure (SphereD d) := (volume : Measure (Space d)).toSphere

instance finite_unitSurface : IsFiniteMeasure (unitSurface d) := by
  unfold unitSurface
  infer_instance

def shellD (f : Space (d+1) → ℂ) (r : ℝ) := ∫ u, f (r • (u : Space (d+1))) ∂unitSurface (d+1)

theorem radiusD_norm (x : SphereD (d+1)) (r : ℝ) : ‖r • (x : Space (d+1))‖ = |r| := by
  have hx : ‖(x : Space (d+1))‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [norm_smul,hx,mul_one,Real.norm_eq_abs]

theorem polarD_integral {f : Space (d+1) → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0:ℝ), r^d • shellD f r := by
  let e := homeomorphUnitSphereProd (Space (d+1))
  let ν : Measure ({(0:Space (d+1))}ᶜ : Set (Space (d+1))) := volume.comap Subtype.val
  let H (z : SphereD (d+1) × Ioi (0:ℝ)) := f ((z.2 : ℝ) • (z.1 : Space (d+1)))
  have mp : MeasurePreserving e ν ((unitSurface (d+1)).prod (Measure.volumeIoiPow d)) := by
    simpa only [finrank_euclideanSpace_fin,Nat.add_sub_cancel,e,ν,unitSurface] using
      (volume : Measure (Space (d+1))).measurePreserving_homeomorphUnitSphereProd
  have he : H ∘ e = f ∘ Subtype.val := by
    funext x
    change f ((e.symm (e x)).1) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hi : Integrable H ((unitSurface (d+1)).prod (Measure.volumeIoiPow d)) := by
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
  change (∫ r : Ioi (0:ℝ), shellD f r ∂Measure.volumeIoiPow d) = _
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r^d).toNNReal • shellD f r)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le d)]

theorem ballD_integral {f : Space (d+1) → ℂ} (hf : Continuous f) (t : ℝ) :
    (∫ x in ball 0 t, f x) = ∫ r in Ioo (0:ℝ) t, r^d • shellD f r := by
  have hi : IntegrableOn f (ball 0 t) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space (d+1)) t)).mono_set ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball,polarD_integral ((integrable_indicator_iff measurableSet_ball).mpr hi),
    ← show (Iio t) ∩ (Ioi (0:ℝ)) = Ioo 0 t from by rw [inter_comm]; rfl,
    ← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h : r < t <;> simp [shellD,indicator,radiusD_norm,abs_of_pos (mem_Ioi.mp hr),h]

theorem shellD_continuous {f : Space (d+1) → ℂ} (hf : Continuous f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Continuous (shellD f) := by
  apply continuous_of_dominated (bound := fun _ => C)
  · intro r
    exact (hf.comp (show Continuous (fun x : SphereD (d+1) => r • (x : Space (d+1))) by fun_prop)).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hb _
  · exact integrable_const _
  · exact ae_of_all _ fun u => hf.comp (show Continuous (fun r : ℝ => r • (u : Space (d+1))) by fun_prop)

theorem polarD_derivative {f : Space (d+1) → ℂ} (hf : Continuous f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x in ball 0 r, f x) (t^d • shellD f t) t := by
  have hc : Continuous (fun r => r^d • shellD f r) :=
    (continuous_id.pow d).smul (shellD_continuous hf hb)
  refine (right_integral_deriv hc t).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [ballD_integral hf,intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo]

end BJ2026
