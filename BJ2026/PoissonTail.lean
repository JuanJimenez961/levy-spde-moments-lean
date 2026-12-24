module

public import BJ2026.MarkCell
public import LevyIntegration.Law.CountLaw
import Mathlib.MeasureTheory.Function.Floor

/-!
# A past-measurable Poisson functional with second but no fourth moment
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ : Space d → ℝ} {D : Set (Space d)} {Y : Ω → ℝ} {r a b : ℝ≥0} {p : ℝ}

def poissonTail (r : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonMeasure r).real {n} ^ (-(1:ℝ)/4)

theorem poisson_sqrt_summable (r : ℝ≥0) :
    Summable (fun n : ℕ => Real.sqrt ((poissonMeasure r).real {n})) := by
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(r:ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (4:ℝ)*r < (n:ℝ)+1 := by
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsucc : ((n:ℝ)+1) * (poissonMeasure r).real {n+1} =
      (r:ℝ) * (poissonMeasure r).real {n} := by
    rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt measureReal_nonneg,mul_pow,Real.sq_sqrt measureReal_nonneg]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n+1)
  rw [hsucc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg

theorem poisson_tail_moment (hr : 0 < r) (p : ℝ) :
    moment (poissonMeasure r) p (poissonTail r) =
      ∑' n : ℕ, ENNReal.ofReal ((poissonMeasure r).real {n} ^ (1-p/4)) := by
  rw [moment,lintegral_countable']
  refine tsum_congr fun n => ?_
  have hn := poissonMeasure_real_singleton_pos n hr
  rw [poissonTail,Real.eNorm_of_nonneg (Real.rpow_nonneg hn.le _),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hn _),← Real.rpow_mul,
    show 1-p/4 = -(1:ℝ)/4*p + 1 by ring,Real.rpow_add hn,Real.rpow_one,
    ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hn.le

theorem poisson_tail_second (hr : 0 < r) : moment (poissonMeasure r) 2 (poissonTail r) ≠ ∞ := by
  rw [poisson_tail_moment hr,show (1:ℝ)-2/4 = 1/2 by norm_num]
  simp_rw [← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _) (poisson_sqrt_summable r)]
  exact ENNReal.ofReal_ne_top

theorem poisson_tail_fourth (hr : 0 < r) : moment (poissonMeasure r) 4 (poissonTail r) = ∞ := by
  rw [poisson_tail_moment hr,show (1:ℝ)-4/4 = 0 by norm_num]
  simp only [Real.rpow_zero,ENNReal.ofReal_one,ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

theorem MarkCell.poisson_variable (A : MarkCell ξ) (ht : ∀ z ∈ A.region, z.1.1 ≤ (a:ℝ)) :
    ∃ K : Ω → ℕ, Measurable[ξ.F a] K ∧
      P.map K = poissonMeasure (ξ.intensity A.region).toNNReal := by
  let B : Unit → Set (Mark d) := fun _ => A.region
  have hb : ∀ i, MeasurableSet (B i) := fun _ => A.meas
  refine ⟨Function.eval () ∘ ξ.counts B,
    ?_,?_⟩
  · have hh := (ξ.adapted a A.region A.meas ht).ennreal_toReal
    let _ := ξ.F a
    exact hh.nat_floor
  rw [← Measure.map_map (measurable_pi_apply _) (ξ.counts_measurable hb),
    ξ.counts_law hb (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
      (fun _ => A.positive) (fun _ => A.finite)]
  exact (measurePreserving_eval (fun _ : Unit =>
    poissonMeasure (ξ.intensity A.region).toNNReal) ()).map_eq

theorem MarkCell.heavy_tail (A : MarkCell ξ) (ht : ∀ z ∈ A.region, z.1.1 ≤ (a:ℝ))
    (hp : ξ.intensity A.region ≠ 0) :
    ∃ Y : Ω → ℝ, Measurable[ξ.F a] Y ∧ moment P 2 Y ≠ ∞ ∧ moment P 4 Y = ∞ := by
  obtain ⟨K,hm,he⟩ := A.poisson_variable ht
  let r := (ξ.intensity A.region).toNNReal
  have hr : 0 < r := ENNReal.toNNReal_pos hp A.finite
  have hy : Measurable (poissonTail r) := measurable_of_countable _
  have h (p : ℝ) : moment P p (poissonTail r ∘ K) = moment (poissonMeasure r) p (poissonTail r) := by
    change _ = moment (poissonMeasure (ξ.intensity A.region).toNNReal) p (poissonTail r)
    rw [← he,moment,moment,lintegral_map (hy.eNorm.pow_const _) (hm.mono (ξ.F.le _) le_rfl)]
    rfl
  exact ⟨_,hy.comp hm,(h 2).trans_ne (poisson_tail_second hr),(h 4).trans (poisson_tail_fourth hr)⟩

end BJ2026
