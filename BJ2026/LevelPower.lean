module

public import BJ2026.Radial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integration of the level inequalities in the Riesz estimate
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

theorem dt_level (u : ℝ≥0∞) : dt {s | ENNReal.ofReal s < u} = u := by
  by_cases hu : u = ∞
  · subst u
    simp [dt,ENNReal.ofReal_lt_top,Real.volume_Ioi]
  rw [dt,Measure.restrict_apply (measurableSet_lt
    (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) measurable_const)]
  have he : {s | ENNReal.ofReal s < u} ∩ Ioi 0 = Ioo 0 u.toReal := by
    ext s
    simp only [mem_inter_iff,mem_ofPred_eq,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.2,(ENNReal.ofReal_lt_iff_lt_toReal h.2.le hu).mp h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le hu).mpr h.2,h.1⟩⟩
  rw [he,Real.volume_Ioo,sub_zero,ENNReal.ofReal_toReal hu]

theorem dt_level_power (u : ℝ≥0∞) (ha : -1 < a) :
    (∫⁻ s in {s | ENNReal.ofReal s < u}, ENNReal.ofReal s ^ a ∂dt) ≤
      (ENNReal.ofReal (a+1))⁻¹ * u ^ (a+1) := by
  have ha' : 0 < a+1 := by linarith
  by_cases hu : u = ∞
  · rw [hu,ENNReal.top_rpow_of_pos ha',ENNReal.mul_top (by simp)]
    exact le_top
  by_cases h0 : u = 0
  · simp [h0,ENNReal.zero_rpow_of_pos ha']
  have hp := ENNReal.toReal_pos h0 hu
  have he : {s | ENNReal.ofReal s < u} ∩ Ioi 0 = Ioo 0 u.toReal := by
    ext s
    simp only [mem_inter_iff,mem_ofPred_eq,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.2,(ENNReal.ofReal_lt_iff_lt_toReal h.2.le hu).mp h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le hu).mpr h.2,h.1⟩⟩
  rw [dt,Measure.restrict_restrict (measurableSet_lt
    (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) measurable_const),he]
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff hp).mpr ha
  calc
    _ = ENNReal.ofReal (∫ s in Ioo 0 u.toReal, s^a) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.rpow_nonneg hs.1.le _)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact ENNReal.ofReal_rpow_of_pos hs.1
    _ ≤ _ := le_of_eq (by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hp.le,
        integral_rpow (Or.inl ha),Real.zero_rpow ha'.ne',sub_zero,div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos ha',
        ← ENNReal.ofReal_rpow_of_pos hp,ENNReal.ofReal_toReal hu])

/-- If a level lies below u divided by 1+C, then its p-th root is
paid for by the unbounded part R. -/
theorem level_power (hp : 0 < p) (hC : C ≠ ∞) (u : ℝ≥0∞) (R : ℝ → ℝ≥0∞)
    (hb : ∀ s, 0 < s → u ≤ C * (ENNReal.ofReal s ^ p⁻¹) + R s) :
    u ^ p ≤ (C+1)^p * ∫⁻ s, (ENNReal.ofReal s ^ (-p⁻¹)) * R s ∂dt := by
  have hc : C + 1 ≠ ∞ := by finiteness
  have hc' : C + 1 ≠ 0 := by positivity
  rw [mul_comm,← ENNReal.div_le_iff (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg hp.le hc),← ENNReal.div_rpow_of_nonneg _ _ hp.le,
    ← dt_level ((u / (C + 1)) ^ p),← setLIntegral_one]
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem (measurableSet_lt
    (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) measurable_const),
    ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with s hs ht
  change 0 < s at ht
  have h := (ENNReal.rpow_lt_rpow_iff (inv_pos.mpr hp)).mpr
    (show ENNReal.ofReal s < (u/(C+1)) ^ p from hs)
  rw [ENNReal.rpow_rpow_inv hp.ne'] at h
  have hh := (ENNReal.mul_le_of_le_div h.le).trans (hb s ht)
  rw [mul_comm _ (C+1),add_mul,one_mul] at hh
  have he := ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)) hh
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [← ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top,neg_add_cancel,ENNReal.rpow_zero]

def highInput (q : ℝ) (f : Space d → ℝ≥0∞) (s : ℝ) (y : Space d) :=
  if ENNReal.ofReal s < f y ^ q then f y else 0

theorem highInput_meas (hf : Measurable f) (q : ℝ) :
    Measurable (Function.uncurry (highInput q f)) :=
  Measurable.ite (measurableSet_lt measurable_fst.ennreal_ofReal
    ((hf.comp measurable_snd).pow_const _)) (hf.comp measurable_snd) measurable_const

theorem highInput_le (hq : 0 < q) (f : Space d → ℝ≥0∞) (s : ℝ) (y : Space d) :
    f y ≤ ENNReal.ofReal s ^ q⁻¹ + highInput q f s y := by
  unfold highInput
  split
  · exact le_add_self
  · rename_i h
    simpa only [add_zero,ENNReal.rpow_rpow_inv hq.ne'] using
      ENNReal.rpow_le_rpow (le_of_not_gt h) (inv_pos.mpr hq).le

theorem integrate_highInput (hf : Measurable f) (hq : 1 < q) :
    (∫⁻ s, ENNReal.ofReal s ^ (-q⁻¹) * (∫⁻ y, highInput q f s y) ∂dt) ≤
      (ENNReal.ofReal (-q⁻¹+1))⁻¹ * ∫⁻ y, f y ^ q := by
  have hm (s) : Measurable (highInput q f s) :=
    (highInput_meas hf q).comp measurable_prodMk_left
  have hm' : Measurable (Function.uncurry fun s y =>
      ENNReal.ofReal s ^ (-q⁻¹) * highInput q f s y) :=
    (measurable_fst.ennreal_ofReal.pow_const _).mul (highInput_meas hf q)
  have hq' := zero_lt_one.trans hq
  have he : -1 < -q⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ hq)
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [lintegral_lintegral_swap hm'.aemeasurable,← lintegral_const_mul _ (hf.pow_const q)]
  apply lintegral_mono
  intro y
  let E := {s | ENNReal.ofReal s < f y ^ q}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_id.ennreal_ofReal measurable_const
  have e (s : ℝ) : ENNReal.ofReal s ^ (-q⁻¹) * highInput q f s y =
      E.indicator (fun u => ENNReal.ofReal u ^ (-q⁻¹)) s * f y := by
    simp [E,highInput,indicator,mul_ite,ite_mul]
  simp_rw [e]
  rw [lintegral_mul_const _ (show Measurable (E.indicator (fun u => ENNReal.ofReal u ^ (-q⁻¹))) from
    (measurable_id.ennreal_ofReal.pow_const _).indicator hE),
    lintegral_indicator hE]
  refine (mul_le_mul_left (dt_level_power (f y ^ q) he) _).trans_eq ?_
  rw [mul_assoc,← ENNReal.rpow_mul,
    show q*(-q⁻¹+1) = q-1 by field_simp; ring,
    show f y ^ (q-1) * f y = f y ^ q from (by
      simpa only [sub_add_cancel,ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := f y) (q-1) 1 (by linarith) zero_le_one).symm)]

end BJ2026
