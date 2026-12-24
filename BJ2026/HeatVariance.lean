module

public import BJ2026.PhysicalColumn

/-!
# Example 9. The second moment on expanding time intervals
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {V : LevyIntegration.Field d Ω} {z : ST d} {D : ST d → ℝ} {g₀ : ℝ → Space d → ℂ}

theorem during_limit {A : ℝ → ℝ≥0∞} (hm : Measurable A) :
    Tendsto (fun T => ∫⁻ t, A t ∂during T) atTop (𝓝 (∫⁻ t, A t ∂dt)) := by
  have he : (⨆ T, ∫⁻ t, A t ∂during T) = ∫⁻ t, A t ∂dt := by
    refine le_antisymm (iSup_le (fun T => lintegral_mono' (during_le T) le_rfl)) ?_
    let F (n : ℕ) (t : ℝ) := if t < n then A t else 0
    have hf (n) : Measurable (F n) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) hm measurable_const
    have h : Monotone F := by
      intro n m hnm t
      dsimp only [F]
      split_ifs with ht hu
      · exact le_rfl
      · exact (hu (ht.trans_le (by exact_mod_cast hnm))).elim
      · exact zero_le
      · exact le_rfl
    have eh (t : ℝ) : A t ≤ ⨆ n, F n t := by
      obtain ⟨n,hnt⟩ := exists_nat_gt t
      exact le_iSup_of_le n (by simp [F,hnt])
    apply le_trans (lintegral_mono eh)
    rw [lintegral_iSup hf h]
    exact iSup_le fun n => le_iSup_of_le (n:ℝ) ((during_indicator _ A).symm.le)
  rw [← he]
  exact tendsto_atTop_iSup fun i j hij => lintegral_mono' (during_mono hij) le_rfl

theorem shifted_power_integral (ha : 0 < a) (q : ℝ) :
    (∫⁻ t, timePower q (t+a) ∂dt) ≠ ∞ ↔ q < -1 := by
  have h : (∫⁻ t, timePower q (t+a) ∂dt) = ∫⁻ t in Ioi a, ‖t ^ q‖ₑ := by
    rw [← dt_lag ha.le,show (fun t => if a < t then timePower q (t-a+a) else 0) =
      (Ioi a).indicator (timePower q) by funext t; simp [indicator],
      dt,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi ha.le)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := ha.trans ht
    rw [timePower,ENNReal.ofReal_rpow_of_pos hp,Real.eNorm_of_nonneg (by positivity)]
  rw [h,← integrableOn_Ioi_rpow_iff ha]
  have hm : Measurable (fun t : ℝ => t ^ q) := measurable_id.pow_const _
  simp only [IntegrableOn,Integrable,hm.aestronglyMeasurable,true_and,HasFiniteIntegral,
    lt_top_iff_ne_top]

theorem heat_second_formula (v₀ : Additive ξ (heatG d) (heat d (α/2)) V)
    (hw : ξ.White) (ha : 0 < α) (T : ℝ) (x : Space d) :
    moment P 2 (pt V (T,x)) = ξ.variance * heatConstant d 2 *
      ∫⁻ s, timePower (-(d:ℝ)/2) (s+α/2) ∂during T := by
  have b₀ : LinearData (heatG d) (heat d (α/2)) :=
    ⟨(heat_continuous _ _).measurable,heat_even _ _,(heat_heat_row d ha le_rfl).linear⟩
  rw [v₀.isometry hw b₀ (fun y => (heat_pos (half_pos ha) y).le),mul_assoc,
    ← lintegral_const_mul' _ _ (show heatConstant d 2 ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply congrArg
  apply lintegral_congr_ae
  filter_upwards [during_mem T] with s hs
  rw [kPower_heat_heat hs.1 (half_pos ha) (heatG_apply d hs.1) zero_lt_two,
    show (d:ℝ)*(1-2)/2 = -(d:ℝ)/2 by ring]
  rfl

theorem heat_variance_unbounded (v₀ : Additive ξ (heatG d) (heat d (α/2)) V)
    (hw : ξ.White) (hv : ξ.variance ≠ 0) (ha : 0 < α) (hd : d ≤ 2) (x : Space d) :
    Tendsto (fun T => moment P 2 (pt V (T,x))) atTop (𝓝 ∞) := by
  have he : (∫⁻ t, timePower (-(d:ℝ)/2) (t+α/2) ∂dt) = ∞ := by
    by_contra h₀
    have h := (shifted_power_integral (half_pos ha) _).mp h₀
    linarith [show (d:ℝ) ≤ 2 by exact_mod_cast hd]
  have ht := during_limit (A := fun t => timePower (-(d:ℝ)/2) (t+α/2))
    ((timePower_meas _).comp (measurable_id.add measurable_const))
  rw [he] at ht
  have hc : heatConstant d 2 ≠ 0 := by unfold heatConstant; positivity
  have hl := ENNReal.Tendsto.const_mul (a := ξ.variance * heatConstant d 2) ht
    (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top (mul_ne_zero hv hc)] at hl
  simpa only [heat_second_formula v₀ hw ha] using hl

end BJ2026
