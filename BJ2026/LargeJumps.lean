module

public import BJ2026.Splitting
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Necessity in the deterministic moment criterion

The proof handles finite, nonnegative Borel weights directly. The
integrability assumption on the law supplies a translate of the weight
integrable for the large-jump sum. The one-point measure controls the
same translate against the intensity measure.
-/

@[expose] public section
open MeasureTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {f : Marks d → ℝ} {I : Ω → ℝ} {g : ℝ → ℝ≥0∞}
    {a : ℝ≥0∞} {p : ℝ}

/-- Theorem 2.2 for a deterministic compensated marked integral. -/
theorem largeJumpIntegrable (hf : Measurable f) (h₂ : moment ξ.intensity 2 f ≠ ∞)
    (hp : ξ.RealPredictable (fun _ => f)) (hi : ξ.CompensatedL2 (fun _ => f) I)
    (hg : Measurable g) (hgf : ∀ x, g x ≠ ∞) (ha : a ≠ ∞)
    (hmul : ∀ x y, g (x + y) ≤ a * g x * g y)
    (hint : (∫⁻ ω, g (I ω) ∂P) ≠ ∞) :
    (∫⁻ z in large f, g (f z) ∂ξ.intensity) ≠ ∞ := by
  let _ := ξ.isProbability
  obtain ⟨hy, he⟩ := splitLargeJumps ξ hf h₂ hp hi
  rw [← lintegral_map' hg.aemeasurable hi.1, he, Measure.lintegral_conv hg] at hint
  obtain ⟨v,hv⟩ := (ae_lt_top (hg.comp measurable_add).lintegral_prod_right' hint).exists
  have hvg : Measurable (fun y => g (v + y)) :=
    hg.comp (measurable_const.add measurable_id)
  have hfin := ne_top_of_le_ne_top hv.ne
    (lintegral_mono' (oneAtomLaw ξ (measurable_large hf) (large_finite hf h₂) hf hy)
      (le_refl (fun y => g (v + y))))
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hvg hf] at hfin
  have ht : (∫⁻ z in large f, g (v + f z) ∂ξ.intensity) ≠ ∞ := by
    intro e
    exact hfin (ENNReal.mul_eq_top.mpr (.inl ⟨ENNReal.ofReal_ne_zero_iff.mpr
      (Real.exp_pos _),e⟩))
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha (hgf (-v))) ht)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ha (hgf (-v)))]
  exact lintegral_mono fun z => by simpa using hmul (-v) (v + f z)

/-- The weight from Corollary 2.3, as an extended nonnegative real. -/
def powerWeight (p x : ℝ) : ℝ≥0∞ := (1 + ‖x‖ₑ ^ (2:ℝ)) ^ (p / 2)

theorem powerWeight_meas (p : ℝ) : Measurable (powerWeight p) :=
  (measurable_const.add (measurable_id.eNorm.pow_const (2:ℝ))).pow_const _

theorem powerWeight_finite (hp : 0 ≤ p) (x : ℝ) : powerWeight p x ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top⟩)

theorem powerWeight_submul (hp : 0 ≤ p) (x y : ℝ) :
    powerWeight p (x + y) ≤ 2 ^ (p / 2) * powerWeight p x * powerWeight p y := by
  have hreal : 1 + |x + y| ^ 2 ≤ 2 * (1 + |x| ^ 2) * (1 + |y| ^ 2) := by
    simp only [sq_abs]
    nlinarith [sq_nonneg (x-y),sq_nonneg (x*y)]
  have h := ENNReal.ofReal_le_ofReal hreal
  have he (z : ℝ) : ENNReal.ofReal (1 + |z| ^ 2) = 1 + ‖z‖ₑ ^ (2:ℕ) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    he, he, he, ENNReal.ofReal_ofNat] at h
  unfold powerWeight
  simp only [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p / 2), ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow h (by positivity)

theorem pow_le_powerWeight (hp : 0 ≤ p) (x : ℝ) :
    ‖x‖ₑ ^ p ≤ powerWeight p x := by
  calc
    _ = (‖x‖ₑ ^ (2:ℝ)) ^ (p / 2) := by rw [← ENNReal.rpow_mul, show (2:ℝ) * (p/2) = p by ring]
    _ ≤ _ := ENNReal.rpow_le_rpow le_add_self (by positivity)

theorem powerWeight_integral [IsProbabilityMeasure P] (hp : 2 ≤ p)
    (hint : moment P p I ≠ ∞) :
    (∫⁻ ω, powerWeight p (I ω) ∂P) ≠ ∞ := by
  have ha : (2:ℝ≥0∞) ^ (p / 2 - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ha (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,hint⟩))
  calc
    _ ≤ ∫⁻ ω, (2:ℝ≥0∞) ^ (p / 2 - 1) * (1 + ‖I ω‖ₑ ^ p) ∂P := by
      refine lintegral_mono fun ω => ?_
      simpa only [powerWeight, ENNReal.one_rpow, ← ENNReal.rpow_mul, show (2:ℝ) * (p/2) = p by ring] using
        ENNReal.rpow_add_le_mul_rpow_add_rpow 1 (‖I ω‖ₑ ^ (2:ℝ)) (by linarith : 1 ≤ p/2)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ha, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one]
      rfl

/-- Necessity in Corollary 2.3, including both zero cases. -/
theorem detMomentNecessary {φ : ST d → ℝ} (hw : ξ.White) (hφ : Measurable φ)
    (h₂ : MemLp φ 2 (base d)) (hi : ξ.IsIntegral (deterministic φ) I)
    (hp : 2 ≤ p) (hint : moment P p I ≠ ∞) :
    moment ξ.intensity p (marked φ) ≠ ∞ := by
  let _ := ξ.isProbability
  have hpred := ξ.deterministic_predictable hφ
  have hc := (hw.integral_iff hpred (ξ.deterministic_energy h₂)).mp hi
  have hfin : moment ξ.intensity 2 (marked φ) ≠ ∞ := by
    rw [← det_isometry hw hφ h₂ hi]
    exact hc.2.1
  have hp' : 0 ≤ p := by linarith
  rw [moment_finite_iff_large (measurable_marked hφ) hp hfin]
  have h := largeJumpIntegrable (measurable_marked hφ) hfin hpred.jump hc
    (powerWeight_meas p) (powerWeight_finite hp')
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
    (powerWeight_submul hp') (powerWeight_integral hp hint)
  exact ne_top_of_le_ne_top h (lintegral_mono fun _ => pow_le_powerWeight hp' _)

end BJ2026
