module

public import BJ2026.DalangTail

/-!
# Comparison of the local integrals in Remark 8 and the one-dimensional case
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

def nearOrigin (f : Space d → ℝ) (F : Space d → ℝ≥0∞) :=
  ∫⁻ x in ball 0 1, F x * ‖f x‖ₑ

def smallTime (F : ℝ → ℝ≥0∞) (t : ℝ) := ∫⁻ s in Ioc 0 t, F s

theorem split_time (F : ℝ → ℝ≥0∞) (ht : 0 < t) :
    (∫⁻ s, F s ∂dt) ≤ smallTime F t + ∫⁻ s in Ioi t, F s := by
  have e : Ioi (0:ℝ) = Ioc 0 t ∪ Ioi t := by
    ext x
    simp only [mem_Ioi,mem_Ioc,mem_union]
    grind
  rw [dt,e]
  exact lintegral_union_le _ _ _

theorem smallTime_le (F : ℝ → ℝ≥0∞) (t : ℝ) : smallTime F t ≤ (∫⁻ s, F s ∂dt) :=
  lintegral_mono' (Measure.restrict_mono_set volume Ioc_subset_Ioi_self) le_rfl

theorem tempered.near_one (hf : tempered f) : nearOrigin f 1 ≠ ∞ := by
  have hi := (hf.local.integrableOn_isCompact (isCompact_closedBall (0:Space d) 1)).mono_set
    ball_subset_closedBall
  simp only [nearOrigin,Pi.one_apply,one_mul]
  exact hi.hasFiniteIntegral.ne

theorem near_scale (f : Space d → ℝ) (F : Space d → ℝ≥0∞)
    (hc : c ≠ 0) (hc' : c ≠ ∞) :
    nearOrigin f (fun x => c * F x) ≠ ∞ ↔ nearOrigin f F ≠ ∞ := by
  simp only [nearOrigin,mul_assoc]
  rw [lintegral_const_mul' _ _ hc']
  exact ⟨fun h he => h (by rw [he,ENNReal.mul_top hc]),ENNReal.mul_ne_top hc'⟩

theorem tempered.near_transfer (hf : tempered f) [NeZero d] (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : ∀ x : Space d, x ≠ 0 → ‖x‖ < 1 → F x ≤ b + c * H x)
    (hi : nearOrigin f H ≠ ∞) : nearOrigin f F ≠ ∞ := by
  have hi' := hf.near_one
  simp only [nearOrigin,Pi.one_apply,one_mul] at hi'
  have hm : Measurable (fun x => b * ‖f x‖ₑ) := measurable_const.mul hf.1.eNorm
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hb hi',ENNReal.mul_ne_top hc hi⟩)
  rw [nearOrigin,nearOrigin,← lintegral_const_mul' _ _ hb,
    ← lintegral_const_mul' _ _ hc,← lintegral_add_left hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae
    (show ∀ᵐ x : Space d ∂volume, x ≠ 0 from ae_iff.mpr (by simp))] with x hx hx'
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_left (he x hx' (mem_ball_zero_iff.mp hx)) _

theorem tempered.dalang_near (hf : tempered f) :
    spatialDalang f ≠ ∞ ↔ nearOrigin f (besselE d 2) ≠ ∞ := hf.dalang_local

theorem tempered.dalang_one {f : Space 1 → ℝ} (hf : tempered f) : spatialDalang f ≠ ∞ := by
  have h := (bessel_origin 1 zero_lt_two).mpr (by norm_num)
  apply hf.dalang_near.mpr
  refine hf.near_transfer h ENNReal.zero_ne_top (fun x _ _ => ?_) hf.near_one
  rw [zero_mul,add_zero]
  exact besselE_radial 2 (by simp)

theorem dalang_dimension_one {κ f : Space 1 → ℝ} {h : Space 1 → ℂ} (A : A1 κ h f) :
    Dalang h := A.dalang_iff.mpr A.c.kernel.dalang_one

end BJ2026
