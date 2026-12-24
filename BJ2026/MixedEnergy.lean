module

public import BJ2026.EnergyTruncation

/-!
# Bilinear forms on real and complex integrable functions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {Q : Space d → ℝ} {u₀ : 𝓢(Space d,ℂ)}
  {uSeq : ℕ → 𝓢(Space d,ℂ)}

variable {φ₁ φ₂ ψ₁ ψ₂ : Space d → ℂ} {f₁ f₂ : Space d → ℝ}

def physCross (k : Space d → ℝ) (φ ψ : Space d → ℂ) (p : Space d × Space d) : ℂ :=
  φ p.1 * conj (ψ p.2) * (k (p.1-p.2) : ℂ)

def freqCross (φ ψ : Space d → ℂ) (x : Space d) : ℂ :=
  𝓕 φ x * conj (𝓕 ψ x)

structure EnergyPair (k Q : Space d → ℝ) (φ ψ : Space d → ℂ) : Prop where
  phys : Integrable (physCross k φ ψ) (volume.prod volume)
  freq : Integrable (freqCross φ ψ) (testLaw Q)
  eq : (∫ p, physCross k φ ψ p ∂volume.prod volume) =
    ∫ ξ, freqCross φ ψ ξ ∂testLaw Q

theorem physCross_meas (hk : Measurable k) (hφ : Measurable φ) (hψ : Measurable ψ) :
    Measurable (physCross k φ ψ) :=
  ((hφ.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp
    (hψ.comp measurable_snd))).mul (Complex.continuous_ofReal.measurable.comp
      (hk.comp (measurable_fst.sub measurable_snd)))

theorem physCross_norm (k : Space d → ℝ) (φ ψ : Space d → ℂ) (p : Space d × Space d) :
    ‖physCross k φ ψ p‖ₑ = ‖φ p.1‖ₑ * ‖ψ p.2‖ₑ * ‖k (p.1-p.2)‖ₑ := by
  simp only [physCross,← ofReal_norm,norm_mul,Complex.norm_real,RCLike.norm_conj,
    ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem freqCross_integrable (hφ : MemLp (𝓕 φ) 2 (testLaw Q)) (hψ : MemLp (𝓕 ψ) 2 (testLaw Q)) :
    Integrable (freqCross φ ψ) (testLaw Q) := by
  have hc : MemLp (fun x => conj (𝓕 ψ x)) 2 (testLaw Q) :=
    hψ.mono (Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable)
      (ae_of_all _ fun _ => by simp)
  exact hφ.integrable_mul hc

theorem ft_add_integrable (hφ : Integrable φ) (hψ : Integrable ψ) :
    𝓕 (φ+ψ) = 𝓕 φ + 𝓕 ψ := by
  exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hφ hψ

theorem ft_real_neg (f : Space d → ℝ) (x : Space d) :
    𝓕 (complexify f) (-x) = conj (𝓕 (complexify f) x) := by
  rw [← massFT_volume,massFT,massFT,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [complexify,phase_symm _ (-x),phase_neg,phase_symm x y,map_mul,Complex.conj_ofReal]

theorem testLaw_integral (hm : Measurable Q) (hn : ∀ x, 0 ≤ Q x) (φ : Space d → ℂ) :
    (∫ x, φ x ∂testLaw Q) = ∫ x, φ x * (Q x : ℂ) := by
  rw [testLaw,spatialLaw,integral_withDensity_eq_integral_toReal_smul hm.eNorm
    (ae_of_all _ fun _ => eNorm_lt_top)]
  simp only [Real.eNorm_of_nonneg (hn _),ENNReal.toReal_ofReal (hn _),Complex.real_smul,mul_comm]

theorem PositiveSpectrum.real_cross (A : PositiveSpectrum k Q) (f₁ f₂ : Space d → ℝ) :
    (∫ ξ, freqCross (complexify f₁) (complexify f₂) ξ ∂testLaw Q) =
      ∫ ξ, freqCross (complexify f₂) (complexify f₁) ξ ∂testLaw Q := by
  rw [testLaw_integral A.meas A.symbol,testLaw_integral A.meas A.symbol,
    ← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [A.pair.hermitian] with x hx
  simp only [complexify,Complex.conj_ofReal] at hx
  simp only [freqCross,ft_real_neg,hx,starRingEnd_self_apply,mul_comm]

theorem physCross_swap (he : Function.Even k) (φ ψ : Space d → ℂ) (p : Space d × Space d) :
    physCross k ψ φ p.swap = conj (physCross k φ ψ p) := by
  simp only [physCross,Prod.fst_swap,Prod.snd_swap,← neg_sub p.1 p.2,he _,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply,mul_comm]

theorem physical_real_cross (he : Function.Even k) (f₁ f₂ : Space d → ℝ) :
    (∫ p, physCross k (complexify f₁) (complexify f₂) p ∂volume.prod volume) =
    (∫ p, physCross k (complexify f₂) (complexify f₁) p ∂volume.prod volume) := by
  rw [← integral_prod_swap]
  simp only [physCross_swap he]
  simp only [physCross,complexify,map_mul,Complex.conj_ofReal]

end BJ2026
