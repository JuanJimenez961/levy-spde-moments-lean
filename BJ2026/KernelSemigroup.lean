module

public import BJ2026.BetaTime

/-!
# Convolution semigroups of the Bessel and Riesz kernels
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

/-- The right side keeps its extended value at every separation. -/
theorem heatMix_semigroup (ha : 0 < a) (hb : 0 < b) (c : ℝ) (x : Space d) :
    (∫⁻ y, heatMix d (gammaWeight a c) y * heatMix d (gammaWeight b c) (y-x)) =
      heatMix d (gammaWeight (a+b) c) x := by
  let K (t : ℝ) (y : Space d) := heat d (2*t) (y-x)
  have hk : Measurable (Function.uncurry K) := by
    unfold K heat LevySHE.heat Function.uncurry
    fun_prop
  have hm : Measurable (fun t => ‖heat d (2*t) x‖ₑ) :=
    ((heat_double_joint d).comp measurable_prodMk_right).eNorm
  rw [show (fun y => heatMix d (gammaWeight a c) y * heatMix d (gammaWeight b c) (y-x)) =
      (fun y => heatMix d (gammaWeight a c) y * mixture (gammaWeight b c) K y) from rfl,
    mixture_swap (gammaWeight_meas _ _) hk (heatMix_meas _ (gammaWeight_meas _ _))]
  rw [add_comm a b]
  refine Eq.trans ?_ (gamma_triangle hb ha c hm)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hk' : Measurable (fun y => ‖K t y‖ₑ) := (hk.comp measurable_prodMk_left).eNorm
  rw [show (fun y => heatMix d (gammaWeight a c) y * ‖K t y‖ₑ) =
        (fun y => ‖K t y‖ₑ * heatMix d (gammaWeight a c) y) from funext fun _ => mul_comm _ _,
    heatMix,mixture_swap (gammaWeight_meas _ _) (heat_double_joint d) hk',
    ← lintegral_const_mul' _ _ (gammaWeight_finite hb c ht')]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  have he := heat_semigroup (show 0 < 2*s by positivity) (show 0 < 2*t by positivity) x
  rw [show (fun y => ‖K t y‖ₑ * ‖heat d (2*s) y‖ₑ) =
        (fun y => ‖heat d (2*s) y‖ₑ * ‖heat d (2*t) (y-x)‖ₑ) from
          funext fun _ => mul_comm _ _,he,show 2*s + 2*t = 2*(t+s) by ring,mul_assoc]

theorem bessel_semigroup (ha : 0 < a) (hb : 0 < b) (x : Space d) :
    (∫⁻ y, ‖bessel d a y‖ₑ * ‖bessel d b (y-x)‖ₑ) = besselE d (a+b) x := by
  rw [besselE,add_div,← heatMix_semigroup (by positivity) (by positivity)]
  apply lintegral_congr_ae
  filter_upwards [besselE_ae d ha,
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae (besselE_ae d hb)]
    with y hy hz
  exact congrArg₂ (· * ·) hy.symm hz.symm

theorem bessel_auto (ha : 0 < a) (x : Space d) :
    auto (bessel d (a/2)) x = besselE d a x := by
  have he := bessel_semigroup (show 0 < a/2 by positivity)
    (show 0 < a/2 by positivity) (-x)
  rw [add_halves,besselE,heatMix_even _ _ x] at he
  simpa only [sub_neg_eq_add,auto,besselE] using he

theorem riesz_mix_ae (ha : 0 < a) (hd : a < d) :
    ∀ᵐ x ∂volume, heatMix d (gammaWeight (a/2) 0) x = ‖riesz d a x‖ₑ := by
  let _ : NeZero d := ⟨(show 0 < d by exact_mod_cast ha.trans hd).ne'⟩
  filter_upwards [show ∀ᵐ x : Space d, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  exact riesz_mixture ha hd hx

theorem riesz_semigroup (ha : 0 < a) (hb : 0 < b) (hd : a+b < d) (hx : x ≠ 0) :
    (∫⁻ y, ‖riesz d a y‖ₑ * ‖riesz d b (y-x)‖ₑ) = ‖riesz d (a+b) x‖ₑ := by
  rw [← riesz_mixture (add_pos ha hb) hd hx,add_div,← heatMix_semigroup
    (by positivity) (by positivity)]
  apply lintegral_congr_ae
  filter_upwards [riesz_mix_ae ha (d := d) (by linarith),
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
      (riesz_mix_ae hb (d := d) (by linarith))] with y hy hz
  exact congrArg₂ (· * ·) hy.symm hz.symm

theorem riesz_auto (ha : 0 < a) (hd : a < d) (hx : x ≠ 0) :
    auto (riesz d (a/2)) x = ‖riesz d a x‖ₑ := by
  have he := riesz_semigroup (show 0 < a/2 by positivity)
    (show 0 < a/2 by positivity) (by rwa [add_halves]) (neg_ne_zero.mpr hx)
  rw [add_halves,riesz_even d a x] at he
  simpa only [auto,sub_neg_eq_add] using he

theorem riesz_origin (ha : 0 < a) (hd : a < d) :
    auto (riesz d (a/2)) 0 = ∞ := by
  have e := heatMix_semigroup (show 0 < a/4 by positivity)
    (show 0 < a/4 by positivity) 0 (0 : Space d)
  have he : auto (riesz d (a/2)) 0 = heatMix d (gammaWeight (a/2) 0) 0 := by
    rw [show a/4+a/4 = a/2 by ring] at e
    refine Eq.trans (lintegral_congr_ae ?_) e
    have h := riesz_mix_ae (show 0 < a/2 by positivity) (d := d) (by linarith)
    rw [show a/2/2 = a/4 by ring] at h
    filter_upwards [h] with y hy
    simp only [add_zero,sub_zero,hy]
  rw [he,mixture_formula d ha]
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
    neg_zero,expo_zero,mul_one]
  have h : (∫⁻ t, timePower ((a-d)/2-1) t ∂dt) = ∞ := by
    have h' := mt (timePower_interval_iff ((a-d)/2-1)).mp (by linarith)
    exact top_unique ((not_ne_iff.mp h').ge.trans (lintegral_mono' (during_le 1) le_rfl))
  rw [h,ENNReal.mul_top (mixConstant_ne d a)]

end BJ2026
