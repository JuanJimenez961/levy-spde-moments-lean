module

public import BJ2026.Multipliers
public import BJ2026.Correlation
public import BJ2026.SpatialYoung
public import LevySHE.Spatial

/-!
# Ordinary integrable color kernels and their spectral measures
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

theorem tempered_integrable (hm : Measurable κ) (hi : Integrable κ) : tempered κ := by
  refine ⟨hm,1,zero_lt_one,hi.norm.mono' ?_ (ae_of_all _ fun x => ?_)⟩
  · exact (((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const
      (-(1:ℝ))).mul hm.norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by simp) (by norm_num))

theorem tempered_bounded (hm : Measurable κ) (hb : ∀ x, ‖κ x‖ ≤ a) :
    tempered κ := by
  let r := (d:ℝ)+1
  have hi : Integrable (fun x : Space d => (1+‖x‖^2)^(-r/2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp [Space,r]
  refine ⟨hm,r/2,by unfold r; positivity,(hi.mul_const a).mono' ?_ (ae_of_all _ fun x => ?_)⟩
  · exact (((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const
      (-(r/2))).mul hm.norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity),← neg_div]
    exact mul_le_mul_of_nonneg_left (hb x) (by positivity)

theorem complexify_integrable (hi : Integrable κ) : Integrable (complexify κ) :=
  Complex.ofRealCLM.integrable_comp hi

theorem spectral_integrable_pair (hm : Measurable κ) (hi : Integrable κ)
    {g : Space d → ℝ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ a)
    (he : 𝓕 (complexify κ) = complexify g) : SpectralPair κ (complexify g) := by
  refine ⟨tempered_integrable hm hi,(tempered_bounded hg hb).ofReal,?_⟩
  rw [← he]
  exact ft_weak (complexify_integrable hi)

theorem massFT_zero (κ : Space d → ℝ) : 𝓕 (complexify κ) 0 = ((∫ x, κ x) : ℂ) := by
  rw [← massFT_volume,massFT]
  simp [phase,complexify,integral_complex_ofReal]

theorem measureFT_density (hm : Measurable κ) (hn : ∀ x, 0 ≤ κ x) :
    measureFT (spatialLaw (fun x => ‖κ x‖ₑ)) = 𝓕 (complexify κ) := by
  funext u
  rw [measureFT,massFT,spatialLaw,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ‖κ x‖ₑ) from hm.eNorm) (ae_of_all _ fun _ => eNorm_lt_top),
    ← massFT_volume,massFT]
  simp only [Real.eNorm_of_nonneg (hn _),ENNReal.toReal_ofReal (hn _),Complex.real_smul,
    mul_one,complexify,mul_comm]

theorem measureFT_zero (μ : Measure (Space d)) :
    measureFT μ 0 = (μ.real univ : ℂ) := by
  simp [measureFT,massFT,phase,Complex.real_smul]

theorem mass_density (hi : Integrable κ) (hn : ∀ x, 0 ≤ κ x) :
    spatialLaw (fun x => ‖κ x‖ₑ) univ = ENNReal.ofReal (∫ x, κ x) := by
  rw [spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  simp only [Real.eNorm_of_nonneg (hn _)]

theorem massFT_factor (a : ℂ) (h : Space d → ℂ) (ξ : Space d) :
    𝓕 (fun x => a * h x) ξ = a * 𝓕 h ξ := by
  rw [← massFT_volume,← massFT_volume,massFT,massFT,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

end BJ2026
