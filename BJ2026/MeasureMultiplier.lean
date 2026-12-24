module

public import BJ2026.GreenFamily
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Fourier multipliers of rapidly decreasing measures
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

variable {μ : Measure (Space d)} {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

variable {τ : Measure (Space d)} {p : ℝ} {f v : Space d → ℝ}

open VectorFourier
open scoped ContDiff

theorem massFT_integral (μ : Measure (Space d)) (g : Space d → ℂ) :
    massFT μ g = fourierIntegral 𝐞 μ (innerSL ℝ (E := Space d)).toLinearMap₁₂ g := by
  funext x
  simp only [massFT,fourierIntegral,phase,Circle.smul_def,smul_eq_mul]
  rfl

theorem Rapid.norm_power (b : Rapid μ g) (n : ℕ) :
    Integrable (fun v => ‖v‖ ^ n * ‖g v‖) μ := by
  refine (b.weight n).mono'
    ((measurable_id.norm.pow_const n).mul b.meas.norm).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)

theorem Rapid.multiplier (b : Rapid μ g) : (massFT μ g).HasTemperateGrowth := by
  let L := innerSL ℝ (E := Space d)
  have hi (n : ℕ) (_ : (n:ℕ∞) ≤ ⊤) := b.norm_power n
  rw [massFT_integral]
  refine ⟨contDiff_fourierIntegral L (N := ⊤) hi,fun n => ?_⟩
  refine ⟨0,∫ v, ‖fourierPowSMulRight L g v n‖ ∂μ,fun x => ?_⟩
  rw [iteratedFDeriv_fourierIntegral L hi b.meas.aestronglyMeasurable le_top,pow_zero,mul_one]
  exact norm_fourierIntegral_le_integral_norm _ _ _ _ _

def RapidMeasure.distribution (b : RapidMeasure μ) : 𝓢'(Space d,ℂ) :=
  let _ := b.finite
  integralCLM ℂ μ

theorem RapidMeasure.on_test (b : RapidMeasure μ) (φ : 𝓢(Space d,ℂ)) :
    b.distribution φ = ∫ x, φ x ∂μ := rfl

theorem RapidMeasure.symbol (b : RapidMeasure μ) : GreenSymbol b.distribution (measureFT μ) := by
  let _ := b.finite
  have hm : (measureFT μ).HasTemperateGrowth := Rapid.multiplier b
  refine ⟨hm,?_⟩
  ext1 φ
  rw [TemperedDistribution.fourier_apply,b.on_test,measureFT_test]
  exact (Function.HasTemperateGrowth.toTemperedDistribution_apply volume hm φ).symm

theorem RapidMeasure.real (b : RapidMeasure μ) : RealDistribution b.distribution := by
  intro φ
  rw [b.on_test,b.on_test,← integral_conj]
  rfl

theorem RapidMeasure.positive (b : RapidMeasure μ) :
    PositiveOnTests (realRestriction b.distribution) := by
  intro φ _ hp
  have e := b.real.restrict φ
  rw [b.on_test] at e
  have he (x) : postcompCLM Complex.ofRealCLM φ x = (φ x : ℂ) := rfl
  simp only [he,integral_complex_ofReal,Complex.ofReal_inj] at e
  rw [← e]
  exact integral_nonneg hp

theorem GreenSymbol.eq (H : GreenSymbol G g) (J : GreenSymbol S g) : G = S := by
  ext1 φ
  rw [H.on_test,J.on_test]

theorem RapidMeasure.injective (b : RapidMeasure μ) (c : RapidMeasure τ)
    (e : b.distribution = c.distribution) : μ = τ := by
  let _ := b.finite
  let _ := c.finite
  exact measure_eq_of_schwartz fun φ => by rw [← b.on_test,← c.on_test,e]

theorem positive_rapid_iff (G : 𝓢'(Space d,ℂ)) :
    RapidConvolver G ∧ RealDistribution G ∧ PositiveOnTests (realRestriction G) ↔
      ∃! μ : Measure (Space d), ∃ b : RapidMeasure μ, G = b.distribution := by
  constructor
  · rintro ⟨h,hG,hp⟩
    obtain ⟨μ,_,b,he⟩ := h.measure hG hp
    have e : G = b.distribution := by
      ext1 φ
      exact he φ
    exact ⟨μ,⟨b,e⟩,fun τ ⟨c,hc⟩ => c.injective b (hc.symm.trans e)⟩
  rintro ⟨μ,⟨b,rfl⟩,_⟩
  exact ⟨b.symbol.rapid,b.real,b.positive⟩

end BJ2026
