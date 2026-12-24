module

public import BJ2026.PositiveInput

/-!
# Polarization on the cone and sesquilinear extension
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

theorem physCross_binomial (k : Space d → ℝ) (φ ψ : Space d → ℂ) :
    physCross k (φ+ψ) (φ+ψ) = (physCross k φ φ + physCross k ψ ψ) +
      (physCross k φ ψ + physCross k ψ φ) := by
  funext p
  simp only [physCross,Pi.add_apply,map_add]
  ring

theorem freqCross_binomial (hφ : Integrable φ) (hψ : Integrable ψ) :
    freqCross (φ+ψ) (φ+ψ) = (freqCross φ φ + freqCross ψ ψ) +
      (freqCross φ ψ + freqCross ψ φ) := by
  funext p
  simp only [freqCross,ft_add_integrable hφ hψ,Pi.add_apply,map_add]
  ring

theorem PositiveInput.cross (T : PositiveInput k f₁) (U : PositiveInput k f₂)
    (A : PositiveSpectrum k Q) (he : Function.Even k) :
    EnergyPair k Q (complexify f₁) (complexify f₂) := by
  have ht := T.diagonal A he
  have hu := U.diagonal A he
  have hs := ((T.add U A).diagonal A he).eq
  have p := T.physical U A he
  have p' := U.physical T A he
  have q := freqCross_integrable (T.transform A) (U.transform A)
  have q' := freqCross_integrable (U.transform A) (T.transform A)
  refine ⟨p,q,?_⟩
  rw [complexify_add,physCross_binomial,freqCross_binomial
    (complexify_integrable T.integrable) (complexify_integrable U.integrable),
    integral_add' (ht.phys.add hu.phys) (p.add p'),
    integral_add' (ht.freq.add hu.freq) (q.add q'),
    integral_add' ht.phys hu.phys,integral_add' ht.freq hu.freq,ht.eq,hu.eq,
    integral_add' p p',integral_add' q q',physical_real_cross he f₂ f₁,A.real_cross f₂ f₁,
    ← two_mul,← two_mul] at hs
  exact mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0) (add_left_cancel hs)

theorem EnergyPair.add_left (h₁ : EnergyPair k Q φ₁ ψ) (h₂ : EnergyPair k Q φ₂ ψ)
    (i₁ : Integrable φ₁) (i₂ : Integrable φ₂) : EnergyPair k Q (φ₁ + φ₂) ψ := by
  have hp : physCross k (φ₁ + φ₂) ψ = physCross k φ₁ ψ + physCross k φ₂ ψ := by
    funext p
    simp only [physCross,Pi.add_apply,add_mul]
  have hf : freqCross (φ₁ + φ₂) ψ = freqCross φ₁ ψ + freqCross φ₂ ψ := by
    funext p
    simp only [freqCross,ft_add_integrable i₁ i₂,Pi.add_apply,add_mul]
  constructor
  · rw [hp]
    exact h₁.phys.add h₂.phys
  · rw [hf]
    exact h₁.freq.add h₂.freq
  · rw [hp,hf,integral_add' h₁.phys h₂.phys,integral_add' h₁.freq h₂.freq,h₁.eq,h₂.eq]

theorem EnergyPair.scale_left (H : EnergyPair k Q φ ψ) (c : ℂ) :
    EnergyPair k Q (fun x => c * φ x) ψ := by
  have hp : physCross k (fun x => c * φ x) ψ = fun p => c * physCross k φ ψ p := by
    funext p
    simp only [physCross,mul_assoc]
  have hf : freqCross (fun x => c * φ x) ψ = fun p => c * freqCross φ ψ p := by
    funext p
    simp only [freqCross,massFT_factor,mul_assoc]
  constructor
  · rw [hp]
    exact H.phys.const_mul c
  · rw [hf]
    exact H.freq.const_mul c
  · rw [hp,hf,integral_const_mul,integral_const_mul,H.eq]

theorem integrable_bar {X : Type*} [MeasurableSpace X] {m : Measure X} {g : X → ℂ}
    (hg : Integrable g m) : Integrable (fun x => conj (g x)) m :=
  hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => by simp)

theorem EnergyPair.symm (H : EnergyPair k Q φ ψ) (he : Function.Even k) :
    EnergyPair k Q ψ φ := by
  have hp : physCross k ψ φ ∘ Prod.swap = fun p => conj (physCross k φ ψ p) :=
    funext (physCross_swap he φ ψ)
  have hf : freqCross ψ φ = fun ξ => conj (freqCross φ ψ ξ) := by
    funext ξ
    simp only [freqCross,map_mul,starRingEnd_self_apply,mul_comm]
  constructor
  · rw [← integrable_swap_iff,hp]
    exact integrable_bar H.phys
  · rw [hf]
    exact integrable_bar H.freq
  · rw [← integral_prod_swap,hf]
    simp only [physCross_swap he,integral_conj,H.eq]

end BJ2026
