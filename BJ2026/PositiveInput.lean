module

public import BJ2026.MixedEnergy

/-!
# Finiteness of the mixed physical and spectral integrals by positivity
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

structure PositiveInput (k f : Space d → ℝ) : Prop where
  meas : Measurable f
  integrable : Integrable f
  pos : ∀ x, 0 ≤ f x
  finite : kernelPair k (testLaw f) 0 ≠ ∞

theorem PositiveSpectrum.energy_real (A : PositiveSpectrum k Q)
    (hm : Measurable f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    kernelPair k (testLaw f) 0 = power2 (testLaw Q) (𝓕 (complexify f)) := by
  rw [A.positive_energy hm hi hn]
  exact congrArg (power2 (testLaw Q)) (measureFT_density hm hn)

theorem PositiveInput.transform (T : PositiveInput k f) (A : PositiveSpectrum k Q) :
    MemLp (𝓕 (complexify f)) 2 (testLaw Q) := by
  rw [← power2_finite (ft_continuous (complexify_integrable T.integrable)).aestronglyMeasurable,
    ← A.energy_real T.meas T.integrable T.pos]
  exact T.finite

theorem complexify_add (f₁ f₂ : Space d → ℝ) :
    complexify (f₁+f₂) = complexify f₁ + complexify f₂ := by
  ext1
  simp [complexify]

theorem PositiveInput.add (T : PositiveInput k f₁) (U : PositiveInput k f₂)
    (A : PositiveSpectrum k Q) : PositiveInput k (f₁+f₂) := by
  have hm := T.meas.add U.meas
  have hi := T.integrable.add U.integrable
  have hn (x) : 0 ≤ (f₁+f₂) x := add_nonneg (T.pos x) (U.pos x)
  refine ⟨hm,hi,hn,?_⟩
  rw [A.energy_real hm hi hn,complexify_add,ft_add_integrable
    (complexify_integrable T.integrable) (complexify_integrable U.integrable)]
  have h := (T.transform A).add (U.transform A)
  exact (power2_finite h.aestronglyMeasurable).mpr h

theorem physCross_diagonal (hk : Measurable k) (he : Function.Even k) (hm : Measurable f) :
    (∫⁻ p, ‖physCross k (complexify f) (complexify f) p‖ₑ ∂volume.prod volume) =
      kernelPair k (testLaw f) 0 := by
  rw [kernelPair_prod hk hm]
  simp only [physCross_norm]
  simp only [complexify,← ofReal_norm,Complex.norm_real,zero_sub,he _]

theorem PositiveInput.physical (T : PositiveInput k f₁) (U : PositiveInput k f₂)
    (A : PositiveSpectrum k Q) (he : Function.Even k) :
    Integrable (physCross k (complexify f₁) (complexify f₂)) (volume.prod volume) := by
  refine ⟨(physCross_meas A.pair.kernel.1 (Complex.continuous_ofReal.measurable.comp T.meas)
    (Complex.continuous_ofReal.measurable.comp U.meas)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def]
  have hv := (T.add U A).finite
  rw [← physCross_diagonal A.pair.kernel.1 he (T.meas.add U.meas)] at hv
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hv.lt_top
  simp only [physCross_norm]
  simp only [complexify,← ofReal_norm,Complex.norm_real,
    Real.norm_of_nonneg (T.pos _),Real.norm_of_nonneg (U.pos _),
    Real.norm_of_nonneg ((T.add U A).pos _)]
  exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (U.pos _))) (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (T.pos _)))) _

theorem integral_axis {X : Type*} [MeasurableSpace X] {m : Measure X} {g : X → ℂ}
    (hm : AEStronglyMeasurable g m) (hp : ∀ x, onPositiveAxis (g x)) :
    (∫ x, g x ∂m) = (↑(∫⁻ x, ‖g x‖ₑ ∂m).toReal : ℂ) := by
  rw [← integral_norm_eq_lintegral_eNorm hm,← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x => (hp x).symm)

theorem PositiveInput.diagonal (T : PositiveInput k f) (A : PositiveSpectrum k Q)
    (he : Function.Even k) : EnergyPair k Q (complexify f) (complexify f) := by
  have hp := T.physical T A he
  have hs := freqCross_integrable (T.transform A) (T.transform A)
  refine ⟨hp,hs,?_⟩
  rw [integral_axis hp.aestronglyMeasurable,integral_axis hs.aestronglyMeasurable,
    physCross_diagonal A.pair.kernel.1 he T.meas,A.energy_real T.meas T.integrable T.pos]
  · simp only [power2,freqCross,← ofReal_norm,norm_mul,RCLike.norm_conj,
      ENNReal.ofReal_mul (norm_nonneg _),ENNReal.rpow_two,sq]
  · intro ξ
    rw [freqCross,Complex.mul_conj',← Complex.ofReal_pow]
    exact onPositiveAxis.real (sq_nonneg _)
  · intro p
    simp only [physCross,complexify,Complex.conj_ofReal,← Complex.ofReal_mul]
    exact onPositiveAxis.real (mul_nonneg (mul_nonneg (T.pos _) (T.pos _)) (A.kernel _))

end BJ2026
