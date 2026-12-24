module

public import BJ2026.SeriesThreshold

/-!
# Limit criteria for a nondecreasing moment function on positive times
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

variable {B : ℝ → ℝ≥0∞}

theorem laplace_upper (hm : MonotoneOn B (Ioi 0)) (hb : 0 < β) (ht : 0 < t) :
    B t ≤ laplace dt β B * expo β (t+1) := by
  rw [← expo_le_iff]
  have hm' : volume.restrict (Ioo t (t+1)) ≤ dt :=
    Measure.restrict_mono_set _ (fun s hs => ht.trans hs.1)
  refine le_trans ?_ (laplace_mono hm' β B)
  have he : ∫⁻ _ in Ioo t (t+1), expo (-β) (t+1) * B t = expo (-β) (t+1) * B t := by
    simp [Real.volume_Ioo]
  refine he.ge.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    (hm ht (ht.trans hs.1) hs.1.le)
  exact mul_le_mul_of_nonpos_left hs.2.le (neg_nonpos.mpr hb.le)

theorem growth_laplace (hm : MonotoneOn B (Ioi 0)) (hb : 0 < β)
    (hi : laplace dt β B ≠ ∞) : growthRate B ≤ (β:EReal) := by
  apply growth_le (ENNReal.mul_ne_top hi (expo_fin β 1))
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine (laplace_upper hm hb ht).trans_eq ?_
  rw [mul_assoc,expo,expo,expo,mul_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm (ENNReal.ofReal (Real.exp (β*t)))]

theorem lower_growth (hC : 0 < C) (he : ∀ᶠ t in atTop, C * expo α t ≤ B t) :
    (α:EReal) ≤ liminf (scaledLog B) atTop := by
  by_contra! hh
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hh
  have hd := sub_neg.mpr (EReal.coe_lt_coe_iff.mp hr')
  have hlim : Tendsto (expo (r-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,ENNReal.ofReal_zero] using!
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hd))
  apply hr.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [he,hlim.eventually (gt_mem_nhds hC),eventually_gt_atTop 0] with t ht hc ht'
  rw [← not_lt,scaledLog_lt ht',not_lt]
  refine le_trans ?_ (le_trans (mul_le_mul_left hc.le _) ht)
  rw [← expo_add,sub_add_cancel]

theorem scaledLog_limit (hm : MonotoneOn B (Ioi 0)) (ht : 0 ≤ T) (hC : 0 < C)
    (h₀ : ∀ t, C ≤ B t)
    (hi : ∀ β, T < β → laplace dt β B ≠ ∞)
    (hl : ∀ α, 0 < α → α < T → ∃ K : ℝ≥0∞, 0 < K ∧ ∀ᶠ t in atTop, K * expo α t ≤ B t) :
    Tendsto (scaledLog B) atTop (𝓝 (T:EReal)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · by_contra! hh
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hh
    have h : (0:ℝ) < r := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt
      (lower_growth (α := 0) (B := B) hC (Eventually.of_forall
        (fun t => by rw [expo_zero,mul_one]; exact h₀ t))) hr)
    obtain ⟨K,hK,he⟩ := hl r h (EReal.coe_lt_coe_iff.mp hr')
    exact hr.not_ge (lower_growth hK he)
  · by_contra! hh
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hh
    have htr := EReal.coe_lt_coe_iff.mp hr
    exact hr'.not_ge (growth_laplace hm (ht.trans_lt htr) (hi r htr))

end BJ2026
