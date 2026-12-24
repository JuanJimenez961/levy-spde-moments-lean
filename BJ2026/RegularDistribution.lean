module

public import BJ2026.ReciprocalBound

/-!
# Regular tempered distributions and real inverse transforms
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {I : Type*} [mI : MeasurableSpace I] {ν : Measure I} {μ : Measure (Space d)}
    {U V : Lp ℂ 2 (ν.prod μ)} {F : I × Space d → ℂ}

open Metric
variable {D : Set (Space d)} {x u : Space d} {g : Space d → ℂ}

theorem tempered.modulus (hg : tempered g) : tempered (fun x => ‖g x‖) := by
  obtain ⟨hm,l,hl,hi⟩ := hg
  exact ⟨hm.norm,l,hl,by simpa only [norm_norm] using hi⟩

def polarCoeff (g : Space d → ℂ) (x : Space d) := g x / (‖g x‖ : ℂ)

theorem polarCoeff_bound (g : Space d → ℂ) (x : Space d) : ‖polarCoeff g x‖ ≤ 1 := by
  by_cases hx : g x = 0
  · simp [polarCoeff,hx]
  rw [polarCoeff,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hx)]

theorem polarCoeff_mul (g : Space d → ℂ) (x : Space d) :
    polarCoeff g x * (‖g x‖ : ℂ) = g x := by
  by_cases hx : g x = 0
  · simp [polarCoeff,hx]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))

theorem polarCoeff_mem (hg : Measurable g) :
    MemLp (polarCoeff g) ∞ (testLaw (fun x => ‖g x‖)) :=
  memLp_top_of_bound (hg.div (Complex.continuous_ofReal.measurable.comp hg.norm)).aestronglyMeasurable
    1 (ae_of_all _ (polarCoeff_bound g))

/-- Embed a regular tempered function without a global polynomial pointwise
bound. Its modulus gives a measure of temperate growth. -/
def tempered.distribution (hg : tempered g) : 𝓢'(Space d,ℂ) :=
  let _ := hg.modulus.testLaw
  Lp.toTemperedDistribution ((polarCoeff_mem hg.1).toLp _)

theorem tempered.distribution_apply (hg : tempered g) (φ : 𝓢(Space d,ℂ)) :
    hg.distribution φ = ∫ x, φ x * g x := by
  have := hg.modulus.testLaw
  rw [tempered.distribution,Lp.toTemperedDistribution_apply]
  refine Eq.trans (integral_congr_ae (g := fun x => φ x * polarCoeff g x) ?_) ?_
  · filter_upwards [(polarCoeff_mem hg.1).coeFn_toLp] with x hx
    rw [hx,smul_eq_mul]
  rw [testLaw_integral hg.1.norm (fun _ => norm_nonneg _)]
  simp only [mul_assoc,polarCoeff_mul]

def RealDistribution (S : 𝓢'(Space d,ℂ)) := ∀ φ : 𝓢(Space d,ℂ), S (barTest φ) = conj (S φ)

theorem tempered.real_inverse (hg : tempered g) (hh : ∀ᵐ x ∂volume, g (-x) = conj (g x)) :
    RealDistribution (𝓕⁻ hg.distribution) := by
  intro φ
  rw [TemperedDistribution.fourierInv_apply,TemperedDistribution.fourierInv_apply,
    hg.distribution_apply,hg.distribution_apply,← integral_conj]
  simp only [inv_bar]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [hh] with x hx
  rw [hx,map_mul,starRingEnd_self_apply,fourierInv_coe,fourier_coe,
    Real.fourierInv_eq_fourier_neg,neg_neg]

end BJ2026
