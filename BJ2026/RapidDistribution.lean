module

public import BJ2026.RapidSmear
public import BJ2026.OpenTests
public import BJ2026.ConfigKernel

/-!
# The measure kernel associated to positive rapidly decreasing distributions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open SchwartzMap
open scoped CompactlySupported ContDiff Topology
variable {d : ℕ} {μ : Measure (Space d)} {T : 𝓢(Space d, ℝ) →L[ℝ] ℝ}
  {φ : 𝓢(Space d,ℝ)} {b : Space d → ℝ}

/-- A test function evaluated at x minus the argument. -/
def reflectedTest (φ : 𝓢(Space d, ℝ)) (hc : HasCompactSupport (⇑φ)) (x : Space d) :
    𝓢(Space d, ℝ) :=
  (hc.comp_homeomorph (Homeomorph.subLeft x)).toSchwartzMap
    ((φ.smooth ⊤).comp (contDiff_const.sub contDiff_id))

/-- The convolution criterion, tested only on smooth compactly supported functions. -/
def RapidDistribution (T : 𝓢(Space d, ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ (φ : 𝓢(Space d,ℝ)) (hc : HasCompactSupport (⇑φ)),
    ∃ ψ : 𝓢(Space d, ℝ), ∀ x, ψ x = T (reflectedTest φ hc x)

theorem RapidDistribution.measure (hT : RapidDistribution T) (hp : PositiveOnTests T) :
    ∃ μ : Measure (Space d), μ.Regular ∧ RapidMeasure μ ∧
      ∀ φ : 𝓢(Space d, ℝ), T φ = ∫ x, φ x ∂μ := by
  obtain ⟨μ,hμ,hh⟩ := hp.radon
  let _ := hμ
  obtain ⟨b,hb,hk,hn,h0⟩ := nonneg_cutoff (Bornology.isBounded_singleton (x := (0:Space d)))
  obtain ⟨ψ,hψ⟩ := hT (hk.toSchwartzMap hb) hk
  have e (x) : ψ x = ∫ y, b (x-y) ∂μ := (hψ x).trans
    (hh _ (hk.comp_homeomorph (Homeomorph.subLeft x)))
  have ha := rapid_of_smear hb.continuous hk hn ((h0 0 rfl).trans_ne one_ne_zero) e
  let _ := ha.finite
  have he : EqOn T (integralCLM ℝ μ) {φ : 𝓢(Space d,ℝ) | HasCompactSupport (⇑φ)} :=
    fun φ hc => hh φ hc
  exact ⟨μ,hμ,ha,fun φ => he.closure T.continuous (integralCLM ℝ μ).continuous
    (dense_hasCompactSupport φ)⟩

theorem sFinite_of_finite_values {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {K : Kernel A B} (h : ∀ x, IsFiniteMeasure (K x)) : IsSFiniteKernel K := by
  let H := Kernel.sum (@Config.piece B _ univ MeasurableSet.univ)
  have e : H.comap K K.measurable = K := by
    ext x s hs
    have h₀ : H (K x) = K x := by
      let _ := h x
      simpa only [Measure.restrict_univ] using
        Config.pieces_eq MeasurableSet.univ (measure_ne_top (K x) univ)
    exact congrArg (· s) h₀
  rw [← e]
  unfold H
  infer_instance

theorem rapid_distribution_kernel {U : ℝ → 𝓢(Space d,ℝ) →L[ℝ] ℝ}
    (hu : ∀ t, RapidDistribution (U t)) (hp : ∀ t, PositiveOnTests (U t))
    (hm : ∀ φ, Measurable (fun t => U t φ)) :
    ∃ S : Kernel ℝ (Space d), IsSFiniteKernel S ∧ (∀ t, RapidMeasure (S t)) ∧
      ∀ t φ, U t φ = ∫ x, φ x ∂S t := by
  choose μ _hr ha he using fun t => (hu t).measure (hp t)
  let _ : ∀ s, IsFiniteMeasure (μ s) := fun s => (ha s).finite
  have hme : Measurable μ := by
    apply measurable_of_schwartz
    intro φ
    have e (t) : (∫ x, φ x ∂μ t) = (U t (postcompCLM Complex.reCLM φ) : ℂ) +
        (U t (postcompCLM Complex.imCLM φ) : ℂ) * Complex.I := by
      rw [he,he]
      have hi := φ.integrable (μ := μ t)
      change _ = ((∫ x, (φ x).re ∂μ t : ℝ) : ℂ) + ((∫ x, (φ x).im ∂μ t : ℝ) : ℂ) * Complex.I
      have hr : (∫ x, (φ x).re ∂μ t) = (∫ x, φ x ∂μ t).re := integral_re hi
      have hi' : (∫ x, (φ x).im ∂μ t) = (∫ x, φ x ∂μ t).im := integral_im hi
      rw [hr,hi',Complex.re_add_im]
    simp_rw [e]
    exact (hm _).complex_ofReal.add ((hm _).complex_ofReal.mul measurable_const)
  exact ⟨⟨μ,hme⟩,sFinite_of_finite_values (fun t => (ha t).finite),ha,he⟩

end BJ2026
