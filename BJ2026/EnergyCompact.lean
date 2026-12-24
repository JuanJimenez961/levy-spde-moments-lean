module

public import BJ2026.EnergyComparison

/-!
# Continuity at zero for compactly supported L² densities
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

def realAuto (f : Space d → ℝ) (y : Space d) : ℝ := (auto f y).toReal

theorem auto_finite_lp (hf : MemLp f 2 volume) (x : Space d) : auto f x ≠ ∞ := by
  have hg : MemLp (fun w => f (w+x)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume x)
  have h : (∫⁻ w, ‖f w * f (w+x)‖ₑ) < ∞ := (hf.integrable_mul hg).hasFiniteIntegral
  simpa only [auto,eNorm_mul] using h.ne

theorem realAuto_continuous (hm : Measurable f) (hf : MemLp f 2 volume)
    (hn : ∀ x, 0 ≤ f x) : Continuous (realAuto f) := by
  have he : realAuto f = fun x => ⟪shiftLp (hf.toLp f) x,hf.toLp f⟫ := by
    ext x
    have h := auto_toReal hm hn (0:Space d) x
    rw [zero_sub,auto_even] at h
    rw [realAuto,h,L2.inner_def]
    rw [← integral_add_right_eq_self _ x]
    refine integral_congr_ae ?_
    filter_upwards [shiftLp_apply hf x,hf.coeFn_toLp] with w hw hy
    simp only [sub_zero,add_sub_cancel_right,Real.inner_apply,hw,hy,mul_comm]
  rw [he]
  exact (shiftLp_continuous _).inner continuous_const

theorem realAuto_support (h₀ : ∀ x, R ≤ ‖x‖ → f x = 0) : HasCompactSupport (realAuto f) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (2*R)) fun x hx => ?_
  rw [realAuto,auto_outside h₀ (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)),
    ENNReal.toReal_zero]

theorem kernelPair_continuous (A : PositiveSpectrum k Q)
    (hm : Measurable f) (hf : MemLp f 2 volume) (hn : ∀ x, 0 ≤ f x)
    (h₀ : ∀ x, R ≤ ‖x‖ → f x = 0) : Continuous (kernelPair k (testLaw f)) := by
  have hc := realAuto_continuous hm hf hn
  have hs := realAuto_support h₀
  have hi := hs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc A.pair.kernel.local
  have he : kernelPair k (testLaw f) =
      fun w => ENNReal.ofReal (convolution (realAuto f) k (ContinuousLinearMap.mul ℝ ℝ) volume w) := by
    ext1 w
    have hj : Integrable (fun x => realAuto f x * k (w-x)) volume := hi w
    rw [kernelPair_density A.pair.kernel.1 hm,← lintegral_neg_eq_self]
    change _ = ENNReal.ofReal (∫ x, realAuto f x * k (w-x))
    rw [ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (A.kernel _))]
    simp only [auto_even,← sub_eq_add_neg,realAuto,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (auto_finite_lp hf _),Real.eNorm_of_nonneg (A.kernel _)]
  rw [he]
  exact ENNReal.continuous_ofReal.comp
    (hs.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hc A.pair.kernel.local)

theorem testLaw_finite_measure (hi : Integrable f volume) : IsFiniteMeasure (testLaw f) :=
  ⟨by
    rw [testLaw,spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact hi.hasFiniteIntegral⟩

theorem PositiveSpectrum.compact_energy (A : PositiveSpectrum k Q)
    (hm : Measurable f) (hf : MemLp f 2 volume) (hn : ∀ x, 0 ≤ f x)
    (h₀ : ∀ x, R ≤ ‖x‖ → f x = 0) (hi : Integrable f volume) :
    kernelPair k (testLaw f) 0 = power2 (testLaw Q) (measureFT (testLaw f)) := by
  have := testLaw_finite_measure hi
  have hc := (kernelPair_continuous A hm hf hn h₀).continuousAt (x := 0)
  exact le_antisymm (A.spatial_le hc.lowerSemicontinuousAt) (A.spectral_le hc)

end BJ2026
