module

public import BJ2026.GreenTail

/-!
# Strict positivity of the two-step kernel in a neighborhood of the origin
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

open scoped RealInnerProductSpace

theorem rho_zero_of_ae (hm : Measurable h) (hz : evenDensity h =ᵐ[volume] 0) : rho h = 0 := by
  refine nonpos_iff_eq_zero.mp (rayleigh_le fun F hf _ => ?_)
  have he : walk (greenMeasure d) (greenJump h) F = 0 := by
    funext x
    change greenStep h F x = 0
    rw [greenStep_integral hm hf,← lintegral_zero (μ := (volume : Measure (Space d)))]
    apply lintegral_congr_ae
    filter_upwards [hz] with u hu
    simp [hu]
  simp [he,pairing]

def minor (h : Space d → ℂ) (x : Space d) :=
  (min 1 (greenWeight 1 x * evenDensity h x)).toReal

theorem minor_meas (hh : Measurable h) : Measurable (minor h) :=
  (measurable_const.min ((greenWeight_meas _).mul (evenDensity_meas hh))).ennreal_toReal

theorem minor_en (h : Space d → ℂ) (x : Space d) :
    ENNReal.ofReal (minor h x) = min 1 (greenWeight 1 x * evenDensity h x) := by
  rw [minor,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))]

theorem minor_bound (h : Space d → ℂ) (x : Space d) :
    ENNReal.ofReal (minor h x) ≤ greenWeight 1 x * evenDensity h x :=
  (minor_en h x).trans_le (min_le_right _ _)

theorem minor_le (h : Space d → ℂ) (x : Space d) :
    ENNReal.ofReal (minor h x) ≤ evenDensity h x :=
  (minor_bound h x).trans (mul_le_of_le_one_left' (greenWeight_le_one _))

theorem minor_mem (A : SpectralPair κ h) (b : Dalang h) : MemLp (minor h) 2 volume := by
  apply (moment_two_iff (minor_meas b.meas).aemeasurable).mp
  refine ne_top_of_le_ne_top b.finite (lintegral_mono_ae ?_)
  filter_upwards [A.evenDensity] with x hx
  rw [Real.eNorm_of_nonneg (show 0 ≤ minor h x from ENNReal.toReal_nonneg),
    ENNReal.rpow_two,sq,minor_en,hx]
  exact (mul_le_of_le_one_left' (min_le_left _ _)).trans (min_le_right _ _)

theorem minor_positive (hm : Measurable h) (hp : 0 < rho h) :
    ¬minor h =ᵐ[volume] 0 := by
  intro hz
  refine hp.ne' (rho_zero_of_ae hm ?_)
  filter_upwards [hz] with x hx
  have he := minor_en h x
  simp only [hx,Pi.zero_apply,ENNReal.ofReal_zero] at he
  by_contra hn
  exact (lt_min zero_lt_one (pos_iff_ne_zero.mpr
    (mul_ne_zero (greenWeight_pos x).ne' hn))).ne he

def secondRow (h : Space d → ℂ) (x : Space d) :=
  walk (greenMeasure d) (greenJump h) (greenJump h 0) x

theorem secondRow_eq (hm : Measurable h) (x : Space d) :
    secondRow h x =
      ∫⁻ y, greenWeight 1 y * (evenDensity h (y-x) * evenDensity h y) := by
  have hw (u : Space d) : Measurable (greenJump h u) :=
    (greenJump_meas hm).comp measurable_prodMk_left
  rw [secondRow,walk,green_integral (show Measurable
    (fun y => greenJump h x y * greenJump h 0 y) from (hw x).mul (hw 0))]
  simp only [greenJump,sub_zero]

theorem minor_overlap (hm : Measurable h) (hf : MemLp (minor h) 2) (x : Space d) :
    ENNReal.ofReal ⟪hf.toLp _,shiftLp (hf.toLp _) (-x)⟫ ≤ secondRow h x := by
  have ht : MemLp (fun y => minor h (y + -x)) 2 :=
    hf.comp_measurePreserving (measurePreserving_add_right volume (-x))
  have he := Lp.ext (ht.coeFn_toLp.trans (shiftLp_apply hf (-x)).symm)
  have hi : Integrable (fun y => minor h y * minor h (y + -x)) volume := hf.integrable_mul ht
  have hh : ∀ᵐ y ∂volume, 0 ≤ minor h y * minor h (y + -x) :=
    ae_of_all _ fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [← he,inner_toLp,ofReal_integral_eq_lintegral_ofReal hi hh,secondRow_eq hm]
  refine lintegral_mono fun y => ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ minor h y from ENNReal.toReal_nonneg),← sub_eq_add_neg,
    mul_comm (evenDensity h (y-x)),← mul_assoc]
  exact mul_le_mul' (minor_bound _ _) (minor_le _ _)

theorem secondRow_origin (A : SpectralPair κ h) (b : Dalang h) (hp : 0 < rho h) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ < r → ε ≤ secondRow h x := by
  have hf := minor_mem A b
  let v := hf.toLp _
  have hv : v ≠ 0 := by
    intro hz
    apply minor_positive b.meas hp
    refine hf.coeFn_toLp.symm.trans ?_
    change (⇑v : Space d → ℝ) =ᵐ[volume] 0
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  have hh : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have he : Continuous (fun x => ⟪v,shiftLp v (-x)⟫) :=
    continuous_const.inner ((shiftLp_continuous v).comp continuous_neg)
  have ho : ∀ᶠ x in 𝓝 (0:Space d), ‖v‖^2/2 < ⟪v,shiftLp v (-x)⟫ :=
    he.continuousAt.eventually (lt_mem_nhds (by
      simp only [neg_zero,shiftLp_zero,real_inner_self_eq_norm_sq]; linarith))
  obtain ⟨r,hr,he'⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨_,ENNReal.ofReal_pos.mpr (half_pos hh),r,hr,fun x hx =>
    (ENNReal.ofReal_le_ofReal (he' (by simpa using hx)).le).trans (minor_overlap b.meas hf x)⟩

end BJ2026
