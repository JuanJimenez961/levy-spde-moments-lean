module

public import BJ2026.DoubleBump
public import BJ2026.HeatSpectrum
public import BJ2026.SpectralProcess

/-!
# Audit of Theorem 4.1(a). Real Schwartz inputs with prescribed heat convolutions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology ContDiff
variable {d : ℕ} {p q t r : ℝ} {φ ψ : 𝓢(Space d,ℂ)} {F : Space d → ℂ}

theorem real_band_limited (d : ℕ) :
    ∃ φ : 𝓢(Space d,ℂ), φ 0 = 1 ∧ (∀ x, conj (φ x) = φ x) ∧
      HasCompactSupport ⇑(𝓕 φ : 𝓢(Space d,ℂ)) := by
  obtain ⟨ψ,_,hc,hp,h₀⟩ := doubleBump_exists d
  refine ⟨𝓕⁻ ψ,h₀,fun x => ?_,?_⟩
  · have he : (↑‖𝓕⁻ ψ x‖ : ℂ) = 𝓕⁻ ψ x := hp x
    exact (congrArg (conj : ℂ → ℂ) he.symm).trans ((Complex.conj_ofReal _).trans he)
  rw [fourier_fourierInv_eq]
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (hc x h.le))

theorem inverse_test_real (he : ∀ x, ψ (-x) = conj (ψ x)) (x : Space d) :
    conj (𝓕⁻ ψ x) = 𝓕⁻ ψ x := by
  rw [fourierInv_coe,Real.fourierInv_eq_fourier_neg,← massFT_volume,massFT,← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  simp only [map_mul,he,phase_neg,starRingEnd_self_apply]

theorem heatH_smooth (d : ℕ) (t : ℝ) : ContDiff ℝ ∞ (heatH d t) := by
  have h : ContDiff ℝ ∞ (fun x : Space d => heatFactor t (angular x)) := by
    simp only [heatFactor,angular,mul_pow]
    exact (((contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const _).exp)
  exact Complex.ofRealCLM.contDiff.comp h

theorem heatH_ne_zero (t : ℝ) (x : Space d) : heatH d t x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem massDilation_fourier (φ : 𝓢(Space d,ℂ)) (n : ℕ) (x : Space d) :
    𝓕 (massDilation φ n) x = 𝓕 φ ((dilationIndex n)⁻¹ • x) := by
  have hp : (↑(dilationIndex n ^ d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero d (dilationIndex_pos n).ne'
  rw [massDilation,fourier_smul,smul_apply,smul_eq_mul,scaleTest_fourier,mul_inv_cancel_left₀ hp]

theorem heatDivide (t : ℝ) (hb : HasCompactSupport ⇑ψ) :
    ∃ χ : 𝓢(Space d,ℂ), ∀ x, χ x = ψ x / heatH d t x := by
  have h₁ : HasCompactSupport (fun x => ψ x * (heatH d t x)⁻¹) :=
    hb.mul_right (f' := (heatH d t)⁻¹)
  have h₂ : ContDiff ℝ ∞ (fun x => ψ x * (heatH d t x)⁻¹) :=
    (ψ.smooth ⊤).mul ((heatH_smooth d t).inv (heatH_ne_zero t))
  exact ⟨h₁.toSchwartzMap h₂,fun x => (div_eq_mul_inv _ _).symm⟩

theorem heatPreimage_symbol (t : ℝ) (hr : ∀ x, conj (φ x) = φ x)
    (hc : HasCompactSupport ⇑(𝓕 φ : 𝓢(Space d,ℂ))) (n : ℕ) :
    ∃ A : 𝓢(Space d,ℂ), (∀ x, conj (A x) = A x) ∧
      (∀ x, 𝓕 A x = 𝓕 φ ((dilationIndex n)⁻¹ • x) / heatH d t x) := by
  have hn := inv_pos.mpr (dilationIndex_pos n)
  let ψ := scaleTest hn (𝓕 φ)
  have hb : HasCompactSupport ⇑ψ := by
    change HasCompactSupport (fun x => 𝓕 φ ((dilationIndex n)⁻¹ • x))
    exact hc.comp_smul hn.ne'
  obtain ⟨χ,hχ⟩ := heatDivide (ψ := ψ) t hb
  have e (x) : χ x = 𝓕 φ ((dilationIndex n)⁻¹ • x) / heatH d t x := by
    rw [hχ,show ψ x = 𝓕 φ ((dilationIndex n)⁻¹ • x) from rfl]
  have he (x) : χ (-x) = conj (χ x) := by
    rw [e,e,smul_neg,real_schwartz_hermitian hr,map_div₀]
    simp [heatH,angular]
  exact ⟨𝓕⁻ χ,inverse_test_real he,fun x => by rw [fourier_fourierInv_eq,e]⟩

theorem signed_heat_input (ht : 0 < t) (hr : ∀ x, conj (φ x) = φ x)
    (hc : HasCompactSupport ⇑(𝓕 φ : 𝓢(Space d,ℂ))) (n : ℕ) :
    ∃ A : 𝓢(Space d,ℂ), (∀ x, conj (A x) = A x) ∧
      (∀ x, 𝓕 A x = 𝓕 φ ((dilationIndex n)⁻¹ • x) / heatH d t x) ∧
      cConv volume A (complexify (heat d t)) =ᵐ[volume] ⇑(massDilation φ n) := by
  obtain ⟨A,hA,he⟩ := heatPreimage_symbol t hr hc n
  refine ⟨A,hA,he,((heat_spectral d ht).test A).unique_left
    (ft_weak ((massDilation φ n).integrable (μ := volume))) (ae_of_all _ fun x => ?_)⟩
  dsimp only
  rw [← fourier_coe,he,div_mul_cancel₀ _ (heatH_ne_zero t x),massDilation_fourier]

end BJ2026
