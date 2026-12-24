module

public import BJ2026.PoissonKernel
public import BJ2026.SpatialRepresentative
public import BJ2026.RieszSpectrum

/-!
# The Fourier multiplier and covariance of the isotropic Cauchy law
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {a b r s t x u : ℝ} {d : ℕ}

def poissonH (d : ℕ) (r : ℝ) (x : Space d) := (Real.exp (-r * angular x) : ℂ)

theorem poisson_fourier (d : ℕ) (hr : 0 < r) :
    𝓕 (complexify (poissonKernel d r)) = poissonH d r := by
  funext x
  rw [heatMix_fourier (poissonWeight_meas _) (poissonWeight_finite _)
    (poisson_integrable d hr) (fun y => (poissonKernel_pos hr y).le)
    (ae_of_all _ (poisson_mixture hr)),poisson_laplace hr (angular_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

theorem poisson_spectral (d : ℕ) (hr : 0 < r) :
    SpectralPair (poissonKernel d r) (poissonH d r) := by
  refine spectral_integrable_pair (a := 1) (g := fun x => Real.exp (-r * angular x))
    (poissonKernel_cont d hr).measurable (poisson_integrable d hr)
    (by unfold angular; fun_prop) (fun x => ?_) (poisson_fourier d hr)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
    (angular_nonneg _))

theorem poissonH_sq (r : ℝ) (x : Space d) :
    ‖poissonH d (r/2) x‖ ^ 2 = Real.exp (-r*angular x) := by
  rw [poissonH,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sq,← Real.exp_add]
  congr 1
  ring

theorem poisson_A1 (d : ℕ) (hr : 0 < r) :
    A1 (poissonKernel d (r/2)) (poissonH d (r/2)) (poissonKernel d r) := by
  refine ⟨poisson_spectral d (half_pos hr),?_,?_,fun x => (poissonKernel_pos hr x).le⟩
  · simp_rw [poissonH_sq]
    refine tempered_bounded (a := 1) (by unfold angular; fun_prop) (fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
      (angular_nonneg _))
  · simp_rw [poissonH_sq]
    exact poisson_spectral d hr

theorem poisson_A2 (d : ℕ) (hr : 0 < r) :
    A2 (poissonKernel d (r/2)) (poissonH d (r/2)) (poissonKernel d r) := by
  refine ⟨fun x => (poissonKernel_pos (half_pos hr) x).le,poissonKernel_even _ _,fun x => ?_,
    fun _ _ => (poissonKernel_cont d (half_pos hr)).continuousAt,
    fun _ _ => (poissonKernel_cont d hr).continuousAt,poissonKernel_even _ _⟩
  rw [onPositiveAxis,poissonH,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

end BJ2026
