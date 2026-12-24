module

public import BJ2026.Correlation
public import BJ2026.Propagation

/-!
# A translated Plancherel formula for modulated spatial kernels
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

theorem WeakTransform.correlation {f g : Space d → ℂ} (a : WeakTransform f g)
    (hf : MemLp f 2) (r : Space d) :
    (∫ ξ, phase r ξ * ((‖g ξ‖^2 : ℝ) : ℂ)) = ∫ w, f (w-r) * conj (f w) := by
  have hu : MemLp (fun w => f (w-r)) 2 :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume r)
  have hg := a.memLp.mp hf
  have hv : MemLp (fun ξ => phase r ξ * g ξ) 2 := hg.of_le
    (((phase_continuous.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable) (ae_of_all _ fun ξ => by simp)
  have b : WeakTransform (fun w => f (w-r)) (fun ξ => phase r ξ * g ξ) := by
    refine ⟨hu.locallyIntegrable (by norm_num),hv.locallyIntegrable (by norm_num),fun φ => ?_⟩
    rw [a.shift]
    exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
  rw [a.inner b hf hu]
  simp only [mul_assoc,Complex.mul_conj',Complex.ofReal_pow]

def modConv (μ : Measure (Space d)) (κ : Space d → ℝ) (ζ : Space d) :=
  cConv μ (fun y => phase y ζ) (complexify κ)

def spatialCost (μ : Measure (Space d)) (κ : Space d → ℝ) :=
  ∫⁻ w, (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ)

def freqWeight (μ : Measure (Space d)) (h : Space d → ℂ) (ζ ξ : Space d) :=
  ‖measureFT μ (ξ+ζ) * h ξ‖ₑ ^ (2:ℝ)

theorem phase_rapid (b : RapidMeasure μ) (ζ : Space d) :
    Rapid μ (fun y => phase y ζ) := by
  have h : Measurable (fun y : Space d => (y,ζ)) := measurable_prodMk_right
  refine ⟨?_,fun n => ?_⟩
  · simpa only [Function.comp_def] using (phase_continuous (d := d)).measurable.comp h
  simpa only [phase_norm,mul_one] using b.integrable n

theorem modConv_weak (b : RapidMeasure μ) (a : SpectralPair κ h) (ζ : Space d) :
    WeakTransform (modConv μ κ ζ) (fun ξ => measureFT μ (ξ+ζ) * h ξ) := by
  let _ := b.finite
  have hh : massFT μ (fun y => phase y ζ) = (fun ξ => measureFT μ (ξ+ζ)) := by
    funext ξ
    simp only [measureFT,massFT,phase_add',mul_one]
  have he := a.eq.conv a.kernel.ofReal a.symbol (phase_rapid b ζ)
  rw [hh] at he
  exact he

theorem eNorm_phase (x y : Space d) : ‖phase x y‖ₑ = 1 := by
  rw [← ofReal_norm,phase_norm,ENNReal.ofReal_one]

theorem eNorm_complex_ofReal (v : ℝ) : ‖(v : ℂ)‖ₑ = ‖v‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,Complex.norm_real]

theorem modConv_energy (μ : Measure (Space d)) (κ : Space d → ℝ) (ζ : Space d) :
    power2 volume (modConv μ κ ζ) ≤ spatialCost μ κ := by
  refine lintegral_mono fun w => ENNReal.rpow_le_rpow
    ((eNorm_integral_le_lintegral_eNorm _).trans ?_) (by norm_num)
  simp only [eNorm_mul,eNorm_phase,one_mul,complexify,eNorm_complex_ofReal,le_refl]

theorem freqWeight_le (b : RapidMeasure μ) (a : SpectralPair κ h) (ζ : Space d) :
    (∫⁻ ξ, freqWeight μ h ζ ξ) ≤ spatialCost μ κ := by
  change power2 volume (fun ξ => measureFT μ (ξ+ζ) * h ξ) ≤ _
  rw [← (modConv_weak b a ζ).energy]
  exact modConv_energy _ _ _

theorem modConv_correlation (b : RapidMeasure μ) (a : SpectralPair κ h)
    (hc : spatialCost μ κ ≠ ∞) (ζ r : Space d) :
    (∫ ξ, phase r (ξ+ζ) * ((freqWeight μ h ζ ξ).toReal : ℂ)) =
    phase r ζ * ∫ w, modConv μ κ ζ (w-r) * conj (modConv μ κ ζ w) := by
  have e := modConv_weak b a ζ
  have h₂ := (power2_finite e.left.aestronglyMeasurable).mp
    (ne_top_of_le_ne_top hc (modConv_energy μ κ ζ))
  rw [← e.correlation h₂ r,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [phase_add',freqWeight,ENNReal.rpow_two,ENNReal.toReal_pow,toReal_eNorm]
  ring

end BJ2026
