module

public import BJ2026.SobolevForm

/-!
# The covariance paired with the squared modulus of a Schwartz function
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

def onPositiveAxis (z : ℂ) : Prop := (↑‖z‖ : ℂ) = z

theorem onPositiveAxis.real (hr : 0 ≤ r) : onPositiveAxis (r : ℂ) := by
  simp [onPositiveAxis,Real.norm_of_nonneg hr]

theorem onPositiveAxis.mul {z w : ℂ} (hz : onPositiveAxis z) (hw : onPositiveAxis w) :
    onPositiveAxis (z*w) := by
  rw [onPositiveAxis,norm_mul,Complex.ofReal_mul,hz,hw]

theorem onPositiveAxis.conjugate {z : ℂ} (hz : onPositiveAxis z) :
    onPositiveAxis (conj z) := by
  simpa [onPositiveAxis] using congrArg (conj : ℂ → ℂ) hz

theorem positive_integral (hp : ∀ x, onPositiveAxis (g x)) :
    (↑(∫ x, ‖g x‖) : ℂ) = ∫ x, g x := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ hp)

theorem positive_integral_norm (hp : ∀ x, onPositiveAxis (g x)) :
    ‖∫ x, g x‖ = ∫ x, ‖g x‖ := by
  rw [← positive_integral hp,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg fun _ => norm_nonneg _)]

theorem positive_integral_enorm (hp : ∀ x, onPositiveAxis (g x)) (hi : Integrable g) :
    ‖∫ x, g x‖ₑ = ∫⁻ x, ‖g x‖ₑ := by
  rw [← ofReal_norm,positive_integral_norm hp,
    ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ (fun _ => norm_nonneg _))]
  simp only [ofReal_norm]

def schwartzSq (u : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) :=
  smulLeftCLM ℂ (⇑u) (postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) u)

theorem schwartzSq_apply (u : 𝓢(Space d,ℂ)) (x : Space d) :
    schwartzSq u x = (↑(‖u x‖^2 : ℝ) : ℂ) := by
  rw [schwartzSq,smulLeftCLM_apply_apply u.hasTemperateGrowth,smul_eq_mul,Complex.ofReal_pow]
  exact Complex.mul_conj' _

theorem inverse_correlation (u : 𝓢(Space d,ℂ)) (z : Space d) :
    𝓕⁻ (schwartzSq (𝓕⁻ u)) z = ∫ x, u (x-z) * conj (u x) := by
  rw [← correlation_formula u.integrable (u.memLp 2),fourierInv_coe,
    Real.fourierInv_eq_fourier_neg,Real.fourier_eq,← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [schwartzSq_apply,fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,
    inner_neg_left,inner_neg_right,neg_neg,real_inner_comm,Circle.smul_def,smul_eq_mul]
  rfl

theorem potential_schwartz (A : A1 κ h f) (u : 𝓢(Space d,ℂ)) :
    potentialEnergy f u =
    ‖∫ z, (↑(‖h z‖ ^ 2 : ℝ) : ℂ) * 𝓕⁻ (schwartzSq u) z‖ₑ := by
  have he := A.c.eq.inverse (schwartzSq u)
  simp only [mul_comm (schwartzSq u _),mul_comm (𝓕⁻ (schwartzSq u) _)] at he
  rw [← he,positive_integral_enorm _ (A.c.kernel.ofReal.mul_test (schwartzSq u))]
  · refine lintegral_congr fun x => ?_
    rw [schwartzSq_apply,eNorm_mul,← ofReal_norm,← ofReal_norm,← ofReal_norm,
      Complex.norm_real,Real.norm_of_nonneg (A.pos _),Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ENNReal.rpow_two]
  · intro x
    rw [schwartzSq_apply]
    exact (onPositiveAxis.real (A.pos _)).mul (onPositiveAxis.real (sq_nonneg _))

theorem spectral_correlation_le (u : 𝓢(Space d,ℂ)) (z : Space d) :
    ‖𝓕⁻ (schwartzSq (𝓕⁻ u)) z‖ₑ ≤ ∫⁻ x, ‖u (x-z)‖ₑ * ‖u x‖ₑ := by
  rw [inverse_correlation]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp only [← ofReal_norm,norm_mul,RCLike.norm_conj,ENNReal.ofReal_mul (norm_nonneg _)]

theorem potential_schwartz_le (A : A1 κ h f) (u : 𝓢(Space d,ℂ)) :
    potentialEnergy f ⇑(𝓕⁻ u : 𝓢(Space d,ℂ)) ≤ spectralForm h (fun x => ‖u x‖ₑ) := by
  rw [potential_schwartz A]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
  rw [eNorm_mul,← ofReal_norm (↑(‖h z‖ ^ 2 : ℝ) : ℂ),Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),density_ennreal]
  exact mul_le_mul_right (spectral_correlation_le u z) _

theorem positive_correlation (u : 𝓢(Space d,ℂ)) (hu : ∀ x, onPositiveAxis (u x))
    (z : Space d) : onPositiveAxis (𝓕⁻ (schwartzSq (𝓕⁻ u)) z) ∧
      ‖𝓕⁻ (schwartzSq (𝓕⁻ u)) z‖ₑ = ∫⁻ x, ‖u (x-z)‖ₑ * ‖u x‖ₑ := by
  rw [inverse_correlation]
  have hp (x) := (hu (x-z)).mul (hu x).conjugate
  have hm : MemLp (fun x => conj (u x)) 2 volume := (u.memLp 2 volume).mono
    (Complex.continuous_conj.comp u.continuous).aestronglyMeasurable (ae_of_all _ fun x => by simp)
  have hi : Integrable (fun x => u (x-z) * conj (u x)) volume :=
    ((u.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume z)).integrable_mul hm
  constructor
  · rw [onPositiveAxis,positive_integral_norm hp,positive_integral hp]
  · rw [positive_integral_enorm hp hi]
    simp only [← ofReal_norm,norm_mul,RCLike.norm_conj,ENNReal.ofReal_mul (norm_nonneg _)]

theorem potential_schwartz_eq (A : A1 κ h f) (u : 𝓢(Space d,ℂ))
    (hu : ∀ x, onPositiveAxis (u x)) :
    potentialEnergy f ⇑(𝓕⁻ u : 𝓢(Space d,ℂ)) = spectralForm h (fun x => ‖u x‖ₑ) := by
  rw [potential_schwartz A,positive_integral_enorm
    (fun z => (onPositiveAxis.real (sq_nonneg ‖h z‖)).mul (positive_correlation u hu z).1)
    (A.c.symbol.mul_test _)]
  refine lintegral_congr fun z => ?_
  rw [eNorm_mul,← ofReal_norm (↑(‖h z‖ ^ 2 : ℝ) : ℂ),Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),density_ennreal,(positive_correlation u hu z).2]

theorem potential_schwartz_bound (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h))
    (u : 𝓢(Space d,ℂ)) (hi : sobolevEnergy u ≠ ∞) :
    potentialEnergy f ⇑(𝓕⁻ u : 𝓢(Space d,ℂ)) ≤ rho h * sobolevEnergy u := by
  have he : pairing (sobolevMeasure d) (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ) = sobolevEnergy u := by
    simp only [pairing,sobolevEnergy,power2,ENNReal.rpow_two,sq]
  refine (potential_schwartz_le A u).trans ?_
  rw [← he]
  exact spectralForm_le A.a u.continuous.measurable.eNorm S (by rw [he]; exact hi)

end BJ2026
