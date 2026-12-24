module

public import BJ2026.Exponent
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace integration on the positive time triangle
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {α β s t : ℝ} {F : ℝ → ℝ≥0∞}

theorem laplace_one (hβ : 0 < β) : (∫⁻ t, expo (-β) t ∂dt) = (ENNReal.ofReal β)⁻¹ := by
  have hi : Integrable (fun t => Real.exp (-β*t)) dt :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0
  rw [show expo (-β) = (fun t => ENNReal.ofReal (Real.exp (-β*t))) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    dt,integral_exp_mul_Ioi (neg_lt_zero.mpr hβ)]
  simp [ENNReal.ofReal_inv_of_pos hβ]

theorem during_indicator (t : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ s, F s ∂during t) = ∫⁻ s, if s < t then F s else 0 ∂dt := by
  rw [← during_restrict,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ s ∂dt, s ∈ Ioi 0 from ae_restrict_mem measurableSet_Ioi] with s hs
  simp [indicator,show 0 < s from hs]

theorem dt_lag (hs : 0 ≤ s) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t, if s < t then F (t-s) else 0 ∂dt) = ∫⁻ r, F r ∂dt := by
  have he : (fun t => if s < t then F (t-s) else 0) =
      (Ioi s).indicator (fun t => F (t-s)) := rfl
  rw [he,dt,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hs),← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_sub_right_eq_self ((Ioi 0).indicator F) s]
  exact lintegral_congr fun t => by simp [indicator,sub_pos]

theorem time_triangle {B : ℝ → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry B)) (β : ℝ) :
    laplace dt β (fun t => ∫⁻ s, B s (t-s) ∂during t) =
      laplace dt β (fun s => laplace dt β (B s)) := by
  let H (t s : ℝ) := if s < t then expo (-β) t * B s (t-s) else 0
  have h : Measurable (Function.uncurry H) := by
    change Measurable (fun z : ℝ × ℝ => if z.2 < z.1 then
      expo (-β) z.1 * B z.2 (z.1-z.2) else 0)
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((expo_meas _).comp measurable_fst).mul (hm.comp
        (measurable_snd.prodMk (measurable_fst.sub measurable_snd)))) measurable_const
  have he (t) : expo (-β) t * (∫⁻ s, B s (t-s) ∂during t) = ∫⁻ s, H t s ∂dt := by
    rw [← lintegral_const_mul' _ _ (expo_fin _ _),during_indicator]
  unfold laplace
  simp_rw [he]
  rw [lintegral_lintegral_swap h.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ s ∂dt, s ∈ Ioi 0 from ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← dt_lag (show 0 ≤ s from le_of_lt hs) (fun r => expo (-β) r * B s r),← lintegral_const_mul' _ _ (expo_fin _ _)]
  apply lintegral_congr
  intro t
  by_cases h : s < t
  · simp only [H,h,ite_true,expo_sub,neg_neg,← mul_assoc]
    rw [mul_comm (expo (-β) s) (expo (-β) t),mul_assoc (expo (-β) t),expo_cancel,mul_one]
  · simp [H,h]

theorem laplace_integral {I : Type*} [MeasurableSpace I] {μ : Measure I} [SFinite μ]
    {B : ℝ → I → ℝ≥0∞} (hm : Measurable (Function.uncurry B)) (β : ℝ) :
    laplace dt β (fun t => ∫⁻ i, B t i ∂μ) =
      ∫⁻ i, laplace dt β (fun t => B t i) ∂μ := by
  have h : Measurable (fun z : ℝ × I => expo (-β) z.1 * B z.1 z.2) :=
    ((expo_meas _).comp measurable_fst).mul hm
  unfold laplace
  simp_rw [← lintegral_const_mul' (expo (-β) _) _ (expo_fin _ _)]
  exact lintegral_lintegral_swap h.aemeasurable

theorem laplace_mul (β : ℝ) (hm : Measurable F) (c : ℝ≥0∞) :
    laplace dt β (fun t => F t * c) = laplace dt β F * c := by
  unfold laplace
  simp_rw [← mul_assoc]
  exact lintegral_mul_const _ ((expo_meas _).mul hm)

theorem laplace_const_mul (β : ℝ) (hm : Measurable F) (c : ℝ≥0∞) :
    laplace dt β (fun t => c * F t) = c * laplace dt β F := by
  simp_rw [mul_comm c]
  exact laplace_mul β hm c

theorem laplace_sum (β : ℝ) {B : ℕ → ℝ → ℝ≥0∞} (hm : ∀ j, Measurable (B j)) :
    laplace dt β (fun t => ∑' j, B j t) = ∑' j, laplace dt β (B j) := by
  unfold laplace
  simp_rw [← ENNReal.tsum_mul_left]
  exact lintegral_tsum (fun j => ((expo_meas _).mul (hm j)).aemeasurable)

theorem growth_ge_laplace (hβ : 0 < β)
    (hb : ∀ T : ℝ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Ioo 0 T, F t ≤ C)
    (h : laplace dt β F = ∞) : (β : EReal) ≤ growthRate F := by
  by_contra! hh
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hh
  obtain ⟨T,hT⟩ := eventually_atTop.1 (growth_eventually hr)
  obtain ⟨C,hC,hb'⟩ := hb T
  have hp : 0 < β-r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr')
  have hf : (∫⁻ t, expo (-β) t * C + expo (-(β-r)) t ∂dt) ≠ ∞ := by
    rw [lintegral_add_right _ (expo_meas _),lintegral_mul_const _ (expo_meas _),
      laplace_one hβ,laplace_one hp]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr hβ)) hC,ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp)⟩
  apply (ne_top_of_le_ne_top hf (a := laplace dt β F) _) h
  apply lintegral_mono_ae
  filter_upwards [show ∀ᵐ s ∂dt, s ∈ Ioi 0 from ae_restrict_mem measurableSet_Ioi] with t ht
  rcases lt_or_ge t T with ht' | ht'
  · exact (mul_le_mul_right (hb' t ⟨ht,ht'⟩) _).trans le_self_add
  · refine le_trans ?_ le_add_self
    rw [show -(β-r) = -β+r by ring,expo_add]
    exact mul_le_mul_right (hT t ht').le _

end BJ2026
