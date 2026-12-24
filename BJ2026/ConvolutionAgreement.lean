module

public import BJ2026.FunctionConvolution
public import BJ2026.GreenBound
public import BJ2026.RieszSpectrum

/-!
# The meaning of convolution in Theorem 4.1(b,c)

Test the ordinary convolution against a Schwartz function. Applying
the same estimate to the absolute value of the input justifies Fubini,
also for the Bessel endpoint p = 1. Thus the ordinary convolution gives
the distribution defined by transposition whenever that operation acts
on Schwartz tests.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026
open SchwartzMap

variable {d : ℕ} {κ u : Space d → ℝ} {p q α : ℝ} {r s : ℝ≥0∞}

/-- The pairing is bilinear and uses no complex conjugation. -/
private theorem conv_pairing (hk : Measurable κ) (hn : ∀ w, 0 ≤ κ w)
    (hm : AEStronglyMeasurable u volume)
    (hi : ∀ᵐ x ∂volume, Integrable (fun y => u y * κ (x-y)))
    (hr : 1 ≤ r) (habs : MemLp (spConv κ volume (fun y => ‖u y‖)) r volume)
    (φ : 𝓢(Space d,ℂ)) :
    (∫ x, φ x * (spConv κ volume u x : ℂ)) =
      ∫ w, (∫ y, φ (y+w) * (u y : ℂ)) * (κ w : ℂ) := by
  let F (x w : Space d) := φ x * ((u (x-w) * κ w : ℝ) : ℂ)
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have h := hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    exact ((φ.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (h.mul (hk.comp measurable_snd).aestronglyMeasurable))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hmeas).mpr
    constructor
    · filter_upwards [hi] with x hx
      have ht := (hx.comp_sub_left x)
      simp only [sub_sub_cancel] at ht
      exact (Complex.ofRealCLM.integrable_comp ht).const_mul (φ x)
    · let _ := ENNReal.HolderConjugate.inv_one_sub_inv' hr
      have h := habs.integrable_mul (φ.memLp ((1-r⁻¹)⁻¹) volume).norm
      refine h.congr (ae_of_all _ fun x => ?_)
      change spConv κ volume (fun y => ‖u y‖) x * ‖φ x‖ = ∫ w, ‖F x w‖
      rw [spConv,← integral_sub_left_eq_self _ volume x,← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [F,norm_mul,Complex.norm_real,sub_sub_cancel,Real.norm_of_nonneg (hn w)]
      rw [mul_comm]
  calc
    _ = ∫ x, ∫ w, F x w := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [spConv,← integral_sub_left_eq_self _ volume x,← integral_complex_ofReal,
        ← integral_const_mul]
      simp only [F,sub_sub_cancel]
    _ = ∫ w, ∫ x, F x w := integral_integral_swap hF
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      rw [← integral_add_right_eq_self (fun x => F x w) w,← integral_mul_const]
      simp only [F,add_sub_cancel_right,Complex.ofReal_mul,mul_assoc]

/-- Embed a real Lᵖ class in the complex tempered distributions. -/
def realLpDistribution (hr : 1 ≤ r) (hu : MemLp u r volume) : 𝓢'(Space d,ℂ) :=
  let _ : Fact (1 ≤ r) := ⟨hr⟩
  Lp.toTemperedDistribution ((hu.ofReal (K := ℂ)).toLp _)

theorem realLpDistribution_apply (hr : 1 ≤ r) (hu : MemLp u r volume)
    (φ : 𝓢(Space d,ℂ)) :
    realLpDistribution hr hu φ = ∫ x, φ x * (u x : ℂ) := by
  let _ : Fact (1 ≤ r) := ⟨hr⟩
  rw [realLpDistribution,Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(hu.ofReal (K := ℂ)).coeFn_toLp] with x hx
  rw [hx,smul_eq_mul]
  rfl

theorem function_transpose (hk : tempered κ) (hn : ∀ w, 0 ≤ κ w)
    (hs : 1 ≤ s) (hu : MemLp u s volume)
    (hi : ∀ᵐ x ∂volume, Integrable (fun y => u y * κ (x-y)))
    (hr : 1 ≤ r) (hc : MemLp (spConv κ volume u) r volume)
    (habs : MemLp (spConv κ volume (fun y => ‖u y‖)) r volume) :
    TransposedConvolution (realLpDistribution hs hu) hk.ofReal.distribution
      (realLpDistribution hr hc) := by
  intro φ ψ hψ
  rw [realLpDistribution_apply,tempered.distribution_apply,
    conv_pairing hk.1 hn hu.aestronglyMeasurable hi hr habs φ]
  apply integral_congr_ae
  filter_upwards with w
  rw [hψ w,realLpDistribution_apply]
  rfl

/-- The ordinary Riesz integral in part (b) satisfies the defining
identity for transposition, with the same input and output exponents. -/
theorem riesz_convolution_transpose (ha : 0 < α) (hd : α < d) (hq : 1 < q)
    (hq' : q < 2*d/α) (he : 1/p = 1/q - α/(2*d))
    (hu : MemLp u (ENNReal.ofReal q) volume) :
    ∃ hp : 1 ≤ ENNReal.ofReal p,
      TransposedConvolution (realLpDistribution (ENNReal.one_le_ofReal.mpr hq.le) hu)
        (riesz_spectral (half_pos ha) (by linarith : α/2 < (d:ℝ))).kernel.ofReal.distribution
        (realLpDistribution hp (riesz_convolution_lp ha hd hq hq' he hu).2.2.1) := by
  have hp : 0 < p := by
    apply one_div_pos.mp
    rw [he,sub_pos,div_lt_div_iff₀ (by linarith : (0:ℝ) < 2*d) (by linarith : 0 < q),
      one_mul,mul_comm]
    exact (lt_div_iff₀ ha).mp hq'
  have hp' : 1 ≤ ENNReal.ofReal p := by
    apply ENNReal.one_le_ofReal.mpr
    have h : 1/p < 1/q := he.trans_lt (sub_lt_self _ (div_pos ha (by linarith)))
    exact (hq.trans ((one_div_lt_one_div hp (by linarith : 0 < q)).mp h)).le
  have hd' : α/2 < (d:ℝ) := by linarith
  exact ⟨hp',function_transpose (riesz_spectral (half_pos ha) hd').kernel
    (riesz_nonneg (half_pos ha) hd') (ENNReal.one_le_ofReal.mpr hq.le) hu
    (riesz_convolution_lp ha hd hq hq' he hu).2.1 hp'
    (riesz_convolution_lp ha hd hq hq' he hu).2.2.1
    (riesz_convolution_lp ha hd hq hq' he hu.norm).2.2.1⟩

/-- The same identification for part (c), including the L¹ endpoint. -/
theorem bessel_convolution_transpose (ha : 0 < α) (hp : 1 ≤ p)
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    TransposedConvolution (realLpDistribution (ENNReal.one_le_ofReal.mpr hp) hu)
      (bessel_spectral d (half_pos ha)).kernel.ofReal.distribution
      (realLpDistribution (ENNReal.one_le_ofReal.mpr hp)
        (bessel_convolution_lp ha hp hu).2.1) :=
  function_transpose (bessel_spectral d (half_pos ha)).kernel (bessel_nonneg _)
    (ENNReal.one_le_ofReal.mpr hp) hu (bessel_convolution_lp ha hp hu).1
    (ENNReal.one_le_ofReal.mpr hp) (bessel_convolution_lp ha hp hu).2.1
    (bessel_convolution_lp ha hp hu.norm).2.1

/-- When the input acts on all Schwartz tests by convolution, the
transposition identity determines the output distribution uniquely. -/
theorem GreenSymbol.transposed_eq {G S T : 𝓢'(Space d,ℂ)} {g : Space d → ℂ}
    (H : GreenSymbol G g) (hT : TransposedConvolution G S T) :
    T = TemperedDistribution.fourierMultiplierCLM ℂ g S := by
  ext1 φ
  exact (hT φ (reflectedAction g φ) (H.reflected φ)).trans
    ((H.transpose S) φ (reflectedAction g φ) (H.reflected φ)).symm

end BJ2026
