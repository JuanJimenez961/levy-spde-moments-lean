module

public import BJ2026.TensorBump

/-!
# Pairing a tempered function with small translates of a Schwartz function
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {k f : Fin d → Space 1 → ℝ} {h g : Fin d → Space 1 → ℂ}
  {K F G H : Space d → ℂ} {u : ℕ → 𝓢(Space 1,ℂ)}

def testedShift (H : Space d → ℂ) (φ : 𝓢(Space d,ℂ)) (z : Space d) :=
  ∫ x, φ (x-z) * H x

theorem testedShift_meas (h : tempered H) (φ : 𝓢(Space d,ℂ)) :
    Measurable (testedShift H φ) := by
  have hm : Measurable (Function.uncurry (fun z x => φ (x-z) * H x)) :=
    (φ.continuous.measurable.comp (measurable_snd.sub measurable_fst)).mul
      (h.1.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem testedShift_eq (H : Space d → ℂ) (φ : 𝓢(Space d,ℂ)) (z : Space d) :
    testedShift H φ z = ∫ y, φ y * H (y+z) := by
  rw [testedShift,← integral_add_right_eq_self _ z]
  simp only [add_sub_cancel_right]

theorem shift_majorant (h : tempered H) (φ : 𝓢(Space d,ℂ)) :
    ∃ b : Space d → ℝ, Measurable b ∧ Integrable b ∧
      ∀ x z : Space d, ‖z‖ ≤ 1 → ‖φ (x-z) * H x‖ ≤ b x := by
  obtain ⟨n,hn⟩ := h.weight
  obtain ⟨C,hC,hc⟩ := schwartz_weight φ n
  refine ⟨fun x => ‖H x‖ / wt n x * (2^n * C),
    (h.1.norm.div (wt_continuous _).measurable).mul_const _,hn.mul_const _,fun x z hz => ?_⟩
  have hw : wt n x ≤ wt n (x-z) * 2^n := by
    have he := wt_sub n (x-z) (-z)
    rw [sub_neg_eq_add,sub_add_cancel,show wt n (-z) = wt n z by rw [wt,wt,norm_neg]] at he
    exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖)
      (by linarith) n) (wt_pos _ _).le)
  dsimp only
  rw [norm_mul,div_mul_eq_mul_div,le_div_iff₀ (wt_pos _ _)]
  calc
    _ ≤ ‖φ (x-z)‖ * ‖H x‖ * (wt n (x-z) * 2^n) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ‖H x‖ * (2^n * (wt n (x-z) * ‖φ (x-z)‖)) := by ring
    _ ≤ _ := by gcongr; exact hc _

theorem testedShift_cont (h : tempered H) (φ : 𝓢(Space d,ℂ)) :
    ContinuousAt (testedShift H φ) 0 := by
  obtain ⟨b,_,hi,hb⟩ := shift_majorant h φ
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun z x => φ (x-z) * H x) (f := fun x => φ (x-0) * H x) b ?_ ?_ hi ?_
  · exact Eventually.of_forall fun _ => ((φ.continuous.measurable.comp
      (measurable_id.sub measurable_const)).mul h.1).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds (0 : Space d) zero_lt_one] with z hz
    exact ae_of_all _ fun x => hb x z (mem_ball_zero_iff.mp hz).le
  · exact ae_of_all _ fun x => ((φ.continuous.comp
      (continuous_const.sub continuous_id)).mul continuous_const).tendsto _

theorem shift_smooth_pair (h : tempered H) (φ : 𝓢(Space d,ℂ))
    (hm : Measurable K) (hi : Integrable K) (hc : Function.support K ⊆ ball 0 1) :
    (∫ y, φ y * ∫ x, K (x-y) * H x) = ∫ z, K z * testedShift H φ z := by
  obtain ⟨b,hbm,hbi,hb⟩ := shift_majorant h φ
  have hm' : Measurable (fun p : Space d × Space d => φ p.1 * (K p.2 * H (p.1+p.2))) :=
    (φ.continuous.measurable.comp measurable_fst).mul
      ((hm.comp measurable_snd).mul (h.1.comp (measurable_fst.add measurable_snd)))
  have hi' : Integrable (fun p : Space d × Space d => φ p.1 * (K p.2 * H (p.1+p.2)))
      (volume.prod volume) := by
    have ha := integrable_roll hbm (hm.norm.comp measurable_neg) hbi
      (hi.norm.comp_neg)
    have hp := (MeasurePreserving.id (volume : Measure (Space d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Space d)))
    have ha' := (hp.integrable_comp ha.aestronglyMeasurable).mpr ha
    apply ha'.mono hm'.aestronglyMeasurable
    filter_upwards with ⟨y,z⟩
    change ‖φ y * (K z * H (y+z))‖ ≤ ‖b (y- -z) * ‖K (- -z)‖‖
    rw [neg_neg,sub_neg_eq_add]
    by_cases hz : K z = 0
    · simp [hz]
    have e := hb (y+z) z (mem_ball_zero_iff.mp (hc hz)).le
    rw [add_sub_cancel_right] at e
    rw [mul_left_comm,norm_mul,norm_mul (b _),norm_norm,mul_comm ‖K z‖]
    exact mul_le_mul_of_nonneg_right (e.trans (Real.le_norm_self _)) (norm_nonneg _)
  calc
    _ = ∫ y, ∫ z, φ y * (K z * H (y+z)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      dsimp only
      rw [← integral_add_right_eq_self (fun x => K (x-y) * H x) y,integral_const_mul]
      simp only [add_sub_cancel_right,add_comm y]
    _ = ∫ z, ∫ y, φ y * (K z * H (y+z)) :=
      integral_integral_swap (f := fun y z => φ y * (K z * H (y+z))) hi'
    _ = _ := by
      simp only [testedShift_eq,mul_left_comm (φ _) (K _),integral_const_mul]

end BJ2026
