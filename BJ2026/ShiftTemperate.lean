module

public import BJ2026.SpatialRepresentative
public import BJ2026.KernelSmear

/-!
# Temperate growth from uniform bounds on translates of a test function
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

variable {τ ν : Measure (Space d)} {g₀ : Space d → ℝ} {n : ℕ} {u₀ : 𝓢(Space d,ℂ)}

def decayFactor (n : ℕ) (x : Space d) := ‖(wt n x)⁻¹‖ₑ

theorem decayFactor_meas (n : ℕ) : Measurable (decayFactor (d := d) n) :=
  (wt_continuous n).measurable.inv.eNorm

theorem decayFactor_pos (n : ℕ) (x : Space d) : decayFactor n x ≠ 0 :=
  eNorm_ne_zero.mpr <| inv_ne_zero (wt_pos _ _).ne'

theorem decayFactor_sub (n : ℕ) (x y : Space d) :
    decayFactor n x * decayFactor n y ≤ decayFactor n (x-y) := by
  unfold decayFactor
  rw [← eNorm_mul,← mul_inv]
  rw [Real.eNorm_of_nonneg (inv_nonneg.mpr (mul_nonneg (wt_pos _ _).le (wt_pos _ _).le)),
    Real.eNorm_of_nonneg (inv_nonneg.mpr (wt_pos _ _).le)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div] using one_div_le_one_div_of_le (wt_pos _ _) (wt_sub n x y)

theorem decayFactor_integrable_iff (μ : Measure (Space d)) (n : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ (-(n:ℝ))) μ ↔
      (∫⁻ x, decayFactor n x ∂μ) ≠ ∞ := by
  have e (x : Space d) : (1 + ‖x‖) ^ (-(n:ℝ)) = (wt n x)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,wt]
  simp_rw [e]
  rw [Integrable,hasFiniteIntegral_def,lt_top_iff_ne_top,
    and_iff_right (show AEStronglyMeasurable (fun x => (wt n x)⁻¹) μ from
      (wt_continuous n).measurable.inv.aestronglyMeasurable)]
  rfl

theorem decayFactor_average (hm : Measurable F) (n : ℕ) (x : Space d) :
    decayFactor n x * (∫⁻ y, decayFactor n y * F y) ≤
      ∫⁻ y, decayFactor n y * F (x+y) := by
  rw [← lintegral_const_mul _ (show Measurable (fun y => decayFactor n y * F y)
      from (decayFactor_meas n).mul hm),
    ← lintegral_sub_right_eq_self (fun y => decayFactor n y * F (x+y)) x]
  apply lintegral_mono
  intro y
  dsimp only
  rw [add_sub_cancel,← mul_assoc,mul_comm (decayFactor n x)]
  exact mul_le_mul_left (decayFactor_sub n y x) _

theorem uniform_shift_temperate [SFinite μ] (hm : Measurable F)
    (hn : (∫⁻ x, F x) ≠ 0) (hc : C ≠ ∞)
    (hb : ∀ y, (∫⁻ x, F (x+y) ∂μ) ≤ C) : μ.HasTemperateGrowth := by
  obtain ⟨n,hi⟩ := (inferInstance :
    (volume : Measure (Space d)).HasTemperateGrowth).exists_integrable
  have hw := (decayFactor_integrable_iff volume n).mp hi
  let W := decayFactor (d := d) n
  have ha : (∫⁻ y, W y * F y) ≠ 0 := by
    intro he
    have hz := (lintegral_eq_zero_iff ((decayFactor_meas n).mul hm)).mp he
    apply hn
    apply (lintegral_eq_zero_iff hm).mpr
    filter_upwards [hz] with y hy
    exact (mul_eq_zero.mp hy).resolve_left (decayFactor_pos _ _)
  refine ⟨n,(decayFactor_integrable_iff μ n).mpr ?_⟩
  have hme : Measurable (Function.uncurry fun x y => W y * F (x+y)) :=
    ((decayFactor_meas n).comp measurable_snd).mul (hm.comp (measurable_fst.add measurable_snd))
  have hle : (∫⁻ x, W x ∂μ) * (∫⁻ y, W y * F y) ≤ (∫⁻ y, W y) * C := by
    rw [← lintegral_mul_const _ (decayFactor_meas n),← lintegral_mul_const _ (decayFactor_meas n)]
    refine (lintegral_mono (decayFactor_average hm n)).trans ?_
    rw [lintegral_lintegral_swap hme.aemeasurable]
    refine lintegral_mono fun y => ?_
    rw [lintegral_const_mul _ (show Measurable (fun x => F (x+y))
      from hm.comp (measurable_id.add measurable_const))]
    exact mul_le_mul_right (hb y) _
  intro h
  change (∫⁻ x, W x ∂μ) = ∞ at h
  rw [h,ENNReal.top_mul ha] at hle
  exact ENNReal.mul_ne_top hw hc (top_le_iff.mp hle)

end BJ2026
