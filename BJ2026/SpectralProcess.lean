module

public import BJ2026.WeakGradient
public import BJ2026.RealInversion
public import LevyIntegration.Variance.Test
public import LevyIntegration.Variance.Martingale
public import Mathlib.Probability.Moments.Covariance

/-!
# Real spatial tests, spectral noise and Hermitian multipliers
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g κ : Space d → ℝ} {u v h : Space d → ℂ} {X Y : ℝ≥0 → Ω → ℝ}
  {Z W : ℝ≥0 → Ω → ℂ} {φ ψ : 𝓢(Space d,ℂ)}

structure TestIntegral (ξ : Noise d P) (f : Space d → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  meas : Measurable f
  mem : MemLp f 2
  proc : ξ.IsIntegralProcess (testField f) X

theorem testIntegral_exists (hw : ξ.White) (hm : Measurable f) (hf : MemLp f 2) :
    ∃ X, TestIntegral ξ f X := by
  obtain ⟨X,hX⟩ := hw.test_process_exists hm hf
  exact ⟨X,hm,hf,hX⟩

theorem TestIntegral.unique (hx : TestIntegral ξ f X) (hy : TestIntegral ξ g Y)
    (he : f =ᵐ[volume] g) (t : ℝ≥0) : X t =ᵐ[P] Y t := by
  refine (hx.proc t).congr_ae (hy.proc t) ((ξ.testField_predictable hx.meas).upTo t)
    ((ξ.testField_predictable hy.meas).upTo t) ?_
  have he' : ∀ᵐ z ∂base d, f z.2 = g z.2 := Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he'] with z hz
  simp only [upTo,testField,indicator]
  split <;> first | exact hz | rfl

theorem TestIntegral.square (hx : TestIntegral ξ f X) (hw : ξ.White) (t : ℝ≥0) :
    MemLp (X t) 2 P := hw.memLp_process (ξ.testField_predictable hx.meas)
  (ξ.testField_energy hx.meas hx.mem) hx.proc t

theorem TestIntegral.centered (hx : TestIntegral ξ f X) (hw : ξ.White) (t : ℝ≥0) :
    (∫ ω, X t ω ∂P) = 0 := hw.mean_zero ((ξ.testField_predictable hx.meas).upTo _)
  (ξ.testField_energy hx.meas hx.mem t) (hx.proc t)

theorem TestIntegral.pair (hx : TestIntegral ξ f X) (hy : TestIntegral ξ g Y) (hw : ξ.White)
    (t s : ℝ≥0) : (∫ ω, X t ω * Y s ω ∂P) =
      ξ.variance.toReal * min (t:ℝ) (s:ℝ) * ∫ x, f x * g x :=
  hw.test_covariance hx.meas hy.meas hx.mem hy.mem (hx.proc t) (hy.proc s)

theorem TestIntegral.cov (hx : TestIntegral ξ f X) (hy : TestIntegral ξ g Y) (hw : ξ.White)
    (t s : ℝ≥0) : covariance (X t) (Y s) P =
      ξ.variance.toReal * min (t:ℝ) (s:ℝ) * ∫ x, f x * g x := by
  have := ξ.isProbability
  rw [covariance_eq_sub (hx.square hw t) (hy.square hw s),hx.centered hw,zero_mul,sub_zero]
  exact hx.pair hy hw t s

def SpectralProcess (ξ : Noise d P) (u : Space d → ℂ) (X : ℝ≥0 → Ω → ℝ) :=
  ∃ f, TestIntegral ξ f X ∧ WeakTransform (complexify f) u

theorem spectralProcess_exists (hw : ξ.White) (hu : MemLp u 2)
    (he : ∀ᵐ x ∂volume, u (-x) = conj (u x)) : ∃ X, SpectralProcess ξ u X := by
  let w := (𝓕⁻ (hu.toLp _) : L2Space d)
  have ht : WeakTransform w u := by
    have h := WeakTransform.fromLp (𝓕⁻ (hu.toLp _))
    rw [fourier_fourierInv_eq] at h
    exact h.congr EventuallyEq.rfl hu.coeFn_toLp
  have hr := ht.real_of_hermitian (Lp.memLp w) he
  have hm : Measurable (fun x => (w x).re) :=
    Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable w).measurable
  obtain ⟨X,hX⟩ := testIntegral_exists hw hm (Lp.memLp w).re
  exact ⟨X,_,hX,ht.congr (hr.mono fun _ h => h.symm) EventuallyEq.rfl⟩

theorem SpectralProcess.unique (hx : SpectralProcess ξ u X) (hy : SpectralProcess ξ v Y)
    (he : u =ᵐ[volume] v) (t : ℝ≥0) : X t =ᵐ[P] Y t := by
  obtain ⟨f,hf,ht⟩ := hx
  obtain ⟨g,hg,hs⟩ := hy
  exact hf.unique hg ((ht.unique_left hs he).mono fun _ h => Complex.ofReal_injective h) t

theorem SpectralProcess.cov (hx : SpectralProcess ξ u X) (hy : SpectralProcess ξ v Y)
    (hw : ξ.White) (t s : ℝ≥0) :
    (covariance (X t) (Y s) P : ℂ) =
      ↑(ξ.variance.toReal * min (t:ℝ) (s:ℝ)) * ∫ x, u x * conj (v x) := by
  obtain ⟨f,hf,ht⟩ := hx
  obtain ⟨g,hg,hs⟩ := hy
  rw [hf.cov hg hw,← hs.inner ht (complexify_lp.mpr hg.mem) (complexify_lp.mpr hf.mem),
    Complex.ofReal_mul,← integral_complex_ofReal]
  simp only [complexify,Complex.conj_ofReal,Complex.ofReal_mul]

theorem real_schwartz_hermitian (hφ : ∀ x, conj (φ x) = φ x) (x : Space d) :
    𝓕 φ (-x) = conj (𝓕 φ x) := by
  have e : barTest φ = φ := by ext1 y; exact hφ y
  rw [← inv_bar,e,fourierInv_coe,Real.fourierInv_eq_fourier_neg,fourier_coe]

/-- The spectral construction needs no physical covariance function. -/
theorem spectral_schwartz (hw : ξ.White) (hm : Measurable h)
    (hs : tempered (fun x => ‖h x‖^2)) (he : ∀ᵐ x ∂volume, h (-x) = conj (h x))
    (hφ : ∀ x, conj (φ x) = φ x) :
    ∃ X, SpectralProcess ξ (fun x => 𝓕 φ x * h x) X := by
  refine spectralProcess_exists hw
    ((memLp_two_iff_integrable_sq_norm ((𝓕 φ).continuous.measurable.mul hm).aestronglyMeasurable).mpr
      (spectral_integrable hs (𝓕 φ))) ?_
  filter_upwards [he] with x hx
  rw [real_schwartz_hermitian hφ,hx,map_mul]

end BJ2026
