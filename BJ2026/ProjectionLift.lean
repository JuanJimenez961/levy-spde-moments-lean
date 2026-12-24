module

public import BJ2026.AndersonKernel

/-!
# Passing an L² test through spatial integration
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}

variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [SigmaFinite Q]
    {Y : LevyIntegration.Field d A} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]
    {T : ℝ} {C : ℝ≥0∞}

omit [SigmaFinite Q] in
theorem inner_raw {F : A → ℝ} (h : MemLp F 2 Q) (v : Lp ℝ 2 Q) :
    ⟪v,h.toLp _⟫ = ∫ x, v x * F x ∂Q := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx,mul_comm]

theorem Plus.mass_ae (h : Plus Q S κ Y) :
    ∀ᵐ z ∂base d, (∫⁻ x, liftMass S κ Y (z,x) ^ (2:ℝ) ∂Q) ≠ ∞ := by
  have hm := (liftMass_meas S h.kernel h.meas).pow_const (2:ℝ)
  have hf := h.finite
  rw [lintegral_prod _ hm.aemeasurable] at hf
  exact (ae_lt_top hm.lintegral_prod_right' hf).mono fun _ hh => hh.ne

omit [SigmaFinite Q] in
theorem test_mass (v : Lp ℝ 2 Q) {F : A → ℝ≥0∞} (h : (∫⁻ x, F x ^ (2:ℝ) ∂Q) ≠ ∞) :
    (∫⁻ x, ‖v x‖ₑ * F x ∂Q) ≠ ∞ := by
  have hm := (Lp.stronglyMeasurable v).measurable
  have hv := (moment_two_iff hm.aemeasurable).mpr (Lp.memLp v)
  have hf := ENNReal.add_ne_top.mpr ⟨hv,h⟩
  rw [moment,← lintegral_add_left (hm.eNorm.pow_const _)] at hf
  refine ne_top_of_le_ne_top hf (lintegral_mono fun x => ?_)
  simp only [ENNReal.rpow_two,sq]
  rcases le_total ‖v x‖ₑ (F x) with ha | ha
  · exact (mul_le_mul_left ha _).trans le_add_self
  · exact (mul_le_mul_right ha _).trans le_self_add

theorem Plus.pair_lift (h : Plus Q S κ Y) (v : Lp ℝ 2 Q) :
    ∀ᵐ z ∂base d, (∫ x, v x * lift S κ Y (z,x) ∂Q) =
      ∫ y, (∫ x, v x * Y ((z.1,y),x) ∂Q) * κ (z.2-y) ∂S z.1 := by
  filter_upwards [h.mass_ae] with z hz
  let H (x : A) (y : Space d) := v x * liftIntegrand κ Y (z,x) y
  have hm : Measurable (Function.uncurry H) :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_fst).mul
      ((liftIntegrand_meas h.kernel h.meas).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hi : Integrable (Function.uncurry H) (Q.prod (S z.1)) := by
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) (lt_top_iff_ne_top.mpr (test_mass v hz))
    simp only [H,Function.uncurry,eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    rfl
  have he (x : A) : v x * lift S κ Y (z,x) = ∫ y, H x y ∂S z.1 := (integral_const_mul _ _).symm
  simp_rw [he]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [H,liftIntegrand,← mul_assoc,integral_mul_const]

variable [IsSFiniteKernel G]

theorem next_pair (b : LinearData G κ) (hy : Measurable Y) (h : BoundedP Q 2 Y)
    (ξ : Noise d P) (a : ST d) (l : ℝ) (v : Lp ℝ 2 Q) :
    ∀ᵐ z ∂ξ.intensity, (∫ x, v x * nextField G κ l Y a (x,z) ∂Q) =
      (l * ∫ y, (∫ x, v x * Y ((z.1.1,y),x) ∂Q) * κ (z.1.2-y)
        ∂lag G a z.1.1) * z.2 := by
  have hh := (lag_plus_sigma (Y := l • Y) b (measurable_const.smul hy) (h.scale l) a).pair_lift v
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ξ.ν)).ae hh] with z hz
  have he (x : A) : v x * nextField G κ l Y a (x,z) =
      v x * lift (lag G a) κ (l • Y) (z.1,x) * z.2 := (mul_assoc _ _ _).symm
  simp_rw [he,integral_mul_const]
  rw [hz,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (v _ ) l,integral_const_mul,mul_assoc]

end BJ2026
