module

public import BJ2026.CovarianceDegree
public import BJ2026.SpatialRepresentative

/-!
# Spectral scaling and the strict threshold in Dalang’s condition
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

open scoped Pointwise

theorem HomogeneousSpectrum.integral_scale (H : HomogeneousSpectrum h a)
    (hm : Measurable F) (ht : 0 < t) :
    (∫⁻ x, F x * symbolDensity h x) =
      timePower a t * ∫⁻ x, F (t • x) * symbolDensity h x := by
  rw [spatial_dilate (show Measurable (fun x => F x * symbolDensity h x) from
      hm.mul (symbolDensity_meas H.meas)) ht,
    ← lintegral_const_mul' _ _ (timePower_finite _ ht),
    ← lintegral_const_mul' _ _ (show ENNReal.ofReal t ^ (d:ℝ) ≠ ∞ from timePower_finite _ ht)]
  apply lintegral_congr_ae
  filter_upwards [H.scale t ht] with x hx
  have he : timePower a t = timePower d t * timePower (a-d) t := by
    rw [timePower_mul _ _ ht,add_sub_cancel]
  rw [hx,he]
  unfold timePower
  ring

theorem HomogeneousSpectrum.measure_scale (H : HomogeneousSpectrum h a)
    {D : Set (Space d)} (hm : MeasurableSet D) (ht : 0 < t) :
    spectralLaw h (t • D) = timePower a t * spectralLaw h D := by
  have hm' : MeasurableSet (t • D) :=
    (MeasurableEquiv.smul₀ t ht.ne').measurableSet_image.mpr hm
  have he (x : Space d) : (t • D).indicator (1 : Space d → ℝ≥0∞) (t • x) =
      D.indicator 1 x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem ((smul_mem_smul_set_iff₀ ht.ne' D x).mpr hx),indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem (mt (smul_mem_smul_set_iff₀ ht.ne' D x).mp hx),
        indicator_of_notMem hx]
  have hm₁ := H.integral_scale (measurable_one.indicator hm') ht
  simp_rw [he,← indicator_mul_left,Pi.one_apply,one_mul,lintegral_indicator hm',
    lintegral_indicator hm] at hm₁
  rw [spectralLaw,withDensity_apply _ hm',withDensity_apply _ hm]
  exact hm₁

theorem HomogeneousSpectrum.resolvent_scale (H : HomogeneousSpectrum h a) (ht : 0 < t) :
    (∫⁻ x, greenWeight (t^2) x * symbolDensity h x) =
      timePower (a-2) t * ∫⁻ x, greenWeight 1 x * symbolDensity h x := by
  rw [H.integral_scale (greenWeight_meas _) ht]
  simp_rw [green_scale ht,mul_assoc]
  rw [lintegral_const_mul' _ _ (timePower_finite _ ht),← mul_assoc,
    timePower_mul _ _ ht,sub_eq_add_neg]

/-- Comparing the resolvents at 1 and 4 rules out equality at the
critical index as well as all larger indices. -/
theorem HomogeneousSpectrum.degree_lt_two (H : HomogeneousSpectrum h a)
    (b : Dalang h) (hn : ¬ h =ᵐ[volume] 0) : a < 2 := by
  by_contra! ha
  have hm : (fun x => greenWeight (2^2) x * symbolDensity h x) ≤ᵐ[volume]
      (fun x => greenWeight 1 x * symbolDensity h x) :=
    ae_of_all _ fun x => mul_le_mul_left (green_monotone _ (by norm_num)) _
  have h₁ : 1 ≤ timePower (a-2) 2 := by
    simpa only [timePower,ENNReal.rpow_zero] using
      (ENNReal.rpow_le_rpow_of_exponent_le (show 1 ≤ ENNReal.ofReal 2 by norm_num)
        (sub_nonneg.mpr ha))
  have hr : (∫⁻ x, greenWeight 1 x * symbolDensity h x) ≤
      ∫⁻ x, greenWeight (2^2) x * symbolDensity h x := by
    rw [H.resolvent_scale zero_lt_two]
    exact le_mul_of_one_le_left zero_le h₁
  apply hn
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hm
    (ne_top_of_le_ne_top b.finite (lintegral_mono_ae hm))
    ((greenWeight_meas _).mul (symbolDensity_meas b.meas)).aemeasurable hr] with x hx
  by_contra h₀
  have hn' : symbolDensity h x ≠ 0 := by
    rw [density_ennreal]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h₀))).ne'
  have hi : symbolDensity h x ≠ ∞ := (density_ennreal _ _).trans_ne ENNReal.ofReal_ne_top
  have ht : greenWeight (2^2) x < greenWeight 1 x := by
    rw [greenWeight,greenWeight,ENNReal.inv_lt_inv,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  exact ht.ne ((ENNReal.mul_left_inj hn' hi).mp hx)

theorem A1.degree_lt [NeZero d] (A : A1 κ h f) (H : SpatialHomogeneity f a)
    (b : Dalang h) (hn : ¬ f =ᵐ[volume] 0) : a < min (d:ℝ) 2 :=
  lt_min (A.c.degree_lt_dim H hn)
    (((A.scale_iff a).mp H).degree_lt_two b (mt A.vanish_iff.mpr hn))

end BJ2026
