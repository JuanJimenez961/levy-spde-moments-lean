module

public import BJ2026.Moments
import all LevyIntegration.Process.Adapted

/-!
# Bounded predictable marked integrands

The local cutoff is bounded on a deterministic set of finite intensity.
The compensation formula and the exact L² construction give the two
identities needed on each grid. The adapted-sum lemma is read from
the pinned integration library.
-/

@[expose] public section
open MeasureTheory Set Filter LevyIntegration LevyIntegration.Noise
open scoped NNReal ENNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {D : Set (Mark d)} {K : ℝ}

/-- A marked field with deterministic bounds in value and support. -/
structure BoundedMark (ξ : Noise d P) (R : MarkField d Ω) (D : Set (Mark d))
    (K : ℝ) : Prop where
  pred : ξ.RealPredictable R
  meas : MeasurableSet D
  finite : ξ.intensity D ≠ ∞
  pos : 0 ≤ K
  bound : ∀ ω a, |R ω a| ≤ K
  support : ∀ ω a, a ∉ D → R ω a = 0

def clock (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω) : ℝ :=
  ∫ a, R ω a ^ 2 ∂ξ.intensity

theorem square_to_enorm (r : ℝ) : ENNReal.ofReal (r^2) = ‖r‖ₑ ^ (2:ℝ) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem pred_restrict (hp : ξ.RealPredictable R) {W : Set (Mark d)}
    (hW : MeasurableSet W) : ξ.RealPredictable (fun ω => W.indicator (R ω)) := by
  refine ⟨hp.measurable.indicator (hW.preimage measurable_snd), ?_⟩
  have hv := hp.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)] at hv ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hv.indicator
    (hW.preimage (((ht.prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd))

namespace BoundedMark
variable (h : BoundedMark ξ R D K)
include h

theorem path_integrable (ω : Ω) : Integrable (R ω) ξ.intensity := by
  have hi : IntegrableOn (fun _ => K) D ξ.intensity := integrableOn_const h.finite
  have hm : AEStronglyMeasurable (R ω) ξ.intensity := (h.pred.path ω).aestronglyMeasurable
  apply ((integrable_indicator_iff h.meas).mpr hi).mono' hm
  filter_upwards with a
  by_cases ha : a ∈ D
  · rw [indicator_of_mem ha,Real.norm_eq_abs]
    exact h.bound _ _
  · simp [h.support ω a ha,ha]

theorem path_square (ω : Ω) : Integrable (fun a => R ω a ^ 2) ξ.intensity := by
  have hi : IntegrableOn (fun _ => K^2) D ξ.intensity := integrableOn_const h.finite
  apply ((integrable_indicator_iff h.meas).mpr hi).mono'
    ((h.pred.path ω).pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with a
  by_cases ha : a ∈ D
  · rw [indicator_of_mem ha, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.bound _ _) _
  · simp [h.support ω a ha,ha]

theorem finite_power {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  let C := ENNReal.ofReal K ^ p
  have hc : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hc h.finite)
  calc
    _ ≤ ∫⁻ _ in univ, ∫⁻ a, D.indicator (fun _ => C) a ∂ξ.intensity ∂P := by
      rw [Measure.restrict_univ]
      apply lintegral_mono
      intro ω
      apply lintegral_mono
      intro a
      dsimp only
      by_cases ha : a ∈ D
      · rw [indicator_of_mem ha, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h.bound ω a)) hp.le
      · simp [h.support ω a ha,ENNReal.zero_rpow_of_pos hp,ha]
    _ = _ := by rw [lintegral_indicator_const h.meas,Measure.restrict_univ,lintegral_const,
      measure_univ,mul_one]

theorem first :
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  simpa only [ENNReal.rpow_one] using h.finite_power (by norm_num : (0:ℝ) < 1)

theorem compensated : ξ.CompensatedL2 R (ξ.centered R) :=
  ⟨ξ.centered_aemeasurable h.pred h.first,
   ne_top_of_le_ne_top (h.finite_power (by norm_num : (0:ℝ) < 2)) (ξ.isometry h.pred h.first),
   fun hp hf => centered_difference_le hp h.pred hf h.first⟩

theorem clock_eq (ω : Ω) :
    ENNReal.ofReal (clock ξ R ω) = moment ξ.intensity 2 (R ω) := by
  rw [clock, ofReal_integral_eq_lintegral_ofReal (h.path_square ω)
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun a => square_to_enorm _

theorem clock_meas : Measurable (clock ξ R) :=
  (h.pred.measurable.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable

omit h in
theorem clock_nonneg (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω) : 0 ≤ clock ξ R ω :=
  integral_nonneg fun _ => sq_nonneg _

theorem clock_integrable : Integrable (clock ξ R) P := by
  refine ⟨h.clock_meas.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def,lt_top_iff_ne_top]
  simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg ((clock_nonneg ξ R) _),h.clock_eq]
  exact h.finite_power (by norm_num)

theorem second :
    (∫ ω, ξ.centered R ω ^ 2 ∂P) = ∫ ω, clock ξ R ω ∂P := by
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg (clock_nonneg ξ R))).mp
  rw [ofReal_integral_eq_lintegral_ofReal h.compensated.memLp_two.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal h.clock_integrable (ae_of_all _ (clock_nonneg ξ R))]
  simp_rw [square_to_enorm,h.clock_eq]
  exact h.compensated.energy_eq h.pred (h.finite_power (by norm_num))

/-- Mean of the shifted square after subtracting its clock. -/
theorem shifted (x : ℝ) :
    Integrable (fun ω => (ξ.centered R ω - x)^2 - clock ξ R ω) P ∧
    (∫ ω, (ξ.centered R ω - x)^2 - clock ξ R ω ∂P) = x^2 := by
  let _ := ξ.isProbability
  have he (ω) : (ξ.centered R ω - x)^2 - clock ξ R ω =
    ξ.centered R ω ^ 2 - clock ξ R ω - 2*x*ξ.centered R ω + x^2 := by ring
  simp_rw [he]
  obtain ⟨hi,hz⟩ := centered_mean h.pred h.first
  have hs := h.compensated.memLp_two.integrable_sq
  have hd : Integrable (fun ω => ξ.centered R ω ^ 2 - clock ξ R ω) P := hs.sub h.clock_integrable
  have hu := hi.const_mul (2*x)
  have hdu : Integrable (fun ω => ξ.centered R ω ^ 2 - clock ξ R ω - 2*x*ξ.centered R ω) P :=
    hd.sub hu
  refine ⟨hdu.add (integrable_const _),?_⟩
  rw [integral_add hdu (integrable_const _), integral_sub hd hu,
    integral_sub hs h.clock_integrable, integral_const_mul, h.second, hz]
  simp

theorem adapted {t : ℝ≥0} (ht : ∀ ω a, ¬(0 < a.1.1 ∧ a.1.1 ≤ (t:ℝ)) → R ω a = 0) :
    Measurable[ξ.F t] (ξ.centered R) ∧ Measurable[ξ.F t] (clock ξ R) := by
  have ha := adapted_sample t h.pred ht (h.pred.integrable_sample h.first)
  have hv := h.pred.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)] at hv
  let c : ℝ → Iic t := fun s => ⟨min s.toNNReal t, min_le_right s.toNNReal t⟩
  have mc : Measurable c :=
    ((show Measurable (fun s : ℝ => s.toNNReal) by fun_prop).min measurable_const).subtype_mk
  have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := t)
  let : MeasurableSpace Ω := ξ.F t
  let W := {z : Ω × Mark d | 0 < z.2.1.1 ∧ z.2.1.1 ≤ (t : ℝ)}
  have hm : MeasurableSet W := (measurableSet_lt measurable_const measurable_snd.fst.fst).inter
    (measurableSet_le measurable_snd.fst.fst measurable_const)
  have hp : Measurable (Function.uncurry R) := by
    let f (q : Ω × Mark d) :=
      R q.1 ((((c q.2.1.1).val : ℝ),q.2.1.2),q.2.2)
    have hf : Measurable f := hv.comp ((((mi.comp ((mc.comp measurable_snd.fst.fst).prodMk
      measurable_fst)).prodMk measurable_snd.fst.snd)).prodMk measurable_snd.snd)
    have he : Function.uncurry R = W.indicator f := by
      funext z
      by_cases hz : z ∈ W
      · rw [indicator_of_mem hz]
        have hc : ((c z.2.1.1).val : ℝ) = z.2.1.1 := by
          dsimp only [c]
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hz.2),Real.coe_toNNReal _ hz.1.le]
        simp [f,hc,Function.uncurry]
      · rw [indicator_of_notMem hz]
        exact ht _ _ hz
    rw [he]
    exact hf.indicator hm
  exact ⟨ha.sub hp.stronglyMeasurable.integral_prod_right'.measurable,
    (hp.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable⟩

end BoundedMark
end BJ2026
