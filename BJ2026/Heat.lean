module

public import BJ2026.IntegrableSymbol

/-!
# Example 3. The normalized Gaussian and its Fourier transform
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}

abbrev heat (d : ℕ) (t : ℝ) (x : Space d) := LevySHE.heat d t x

def heatH (d : ℕ) (t : ℝ) (x : Space d) := (heatFactor t (angular x) : ℂ)

theorem heat_pos (ht : 0 < t) (x : Space d) : 0 < heat d t x := LevySHE.heat_pos _ ht _

theorem heat_even (d : ℕ) (t : ℝ) : Function.Even (heat d t) := by
  intro x
  simp [heat,LevySHE.heat]

theorem heat_continuous (d : ℕ) (t : ℝ) : Continuous (heat d t) := by
  unfold heat LevySHE.heat
  fun_prop

theorem heat_joint (d : ℕ) : Measurable (Function.uncurry (heat d)) := by
  unfold heat LevySHE.heat Function.uncurry
  fun_prop

theorem heatH_continuous (d : ℕ) (t : ℝ) : Continuous (heatH d t) := by
  unfold heatH heatFactor angular
  fun_prop

theorem heatFactor_le_one (ht : 0 ≤ t) (w : ℝ) : heatFactor t w ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by norm_num))

theorem heatH_sq (d : ℕ) (t : ℝ) (x : Space d) :
    ‖heatH d t x‖ ^ 2 = heatFactor (2*t) (angular x) := by
  rw [heatH,Complex.norm_real,heatFactor,Real.norm_of_nonneg (by positivity),
    ← Real.exp_nat_mul,heatFactor]
  congr 1
  push_cast
  ring

theorem gaussian_fourier (hb : 0 < b) (u : Space d) :
    𝓕 (fun x : Space d => (Real.exp (-b * ‖x‖^2) : ℂ)) u =
      (((π/b)^((d:ℝ)/2) * Real.exp (-π^2 * ‖u‖^2/b) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_cpow (by positivity)]
  simp only [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  simpa only [Space,finrank_euclideanSpace,Fintype.card_fin] using
    fourier_gaussian_innerProductSpace (show 0 < (b : ℂ).re from hb) u

theorem heat_fourier (d : ℕ) (ht : 0 < t) : 𝓕 (complexify (heat d t)) = heatH d t := by
  funext u
  have he : complexify (heat d t) = fun x : Space d =>
      (((2*π*t)^(-(d:ℝ)/2) : ℝ) : ℂ) *
        (Real.exp (-((2*t)⁻¹) * ‖x‖^2) : ℂ) := by
    funext x
    rw [complexify,heat,LevySHE.heat,Complex.ofReal_mul,
      show -‖x‖^2/(2*t) = -((2*t)⁻¹) * ‖x‖^2 by ring]
  rw [he,massFT_factor,gaussian_fourier (by positivity),← Complex.ofReal_mul,
    ← mul_assoc,div_inv_eq_mul,show π*(2*t) = 2*π*t by ring,
    ← Real.rpow_add (by positivity),show -(d:ℝ)/2 + (d:ℝ)/2 = 0 by ring,
    Real.rpow_zero,one_mul,heatH,heatFactor,angular,div_inv_eq_mul]
  congr 2
  ring

theorem heat_integral (d : ℕ) (ht : 0 < t) : ∫ x, heat d t x = 1 := by
  rw [← Complex.ofReal_inj,← integral_complex_ofReal,← massFT_zero,heat_fourier d ht]
  simp [heatH,heatFactor,angular]

theorem heat_integrable (d : ℕ) (ht : 0 < t) : Integrable (heat d t) :=
  Integrable.of_integral_ne_zero ((heat_integral d ht).trans_ne one_ne_zero)

theorem heat_spectral (d : ℕ) (ht : 0 < t) : SpectralPair (heat d t) (heatH d t) := by
  refine spectral_integrable_pair (g := fun x => heatFactor t (angular x))
    (heat_continuous _ _).measurable (heat_integrable d ht)
    (by unfold heatFactor angular; fun_prop) (a := 1) ?_ (heat_fourier d ht)
  intro x
  rw [Real.norm_of_nonneg (show 0 ≤ heatFactor t (angular x) from (Real.exp_pos _).le)]
  exact heatFactor_le_one ht.le _

theorem heat_A1 (d : ℕ) (ht : 0 < t) : A1 (heat d (t/2)) (heatH d (t/2)) (heat d t) := by
  refine ⟨heat_spectral d (by positivity),?_,?_,fun x => (heat_pos ht x).le⟩
  · simp_rw [heatH_sq,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    refine tempered_bounded (a := 1) (by unfold heatFactor angular; fun_prop) (fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ heatFactor t (angular x) from (Real.exp_pos _).le)]
    exact heatFactor_le_one ht.le _
  · simp_rw [heatH_sq,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact heat_spectral d ht

def heatConstant (d : ℕ) (p : ℝ) :=
  ENNReal.ofReal ((2*π)^(-p*d/2) * (π/(p/2))^((d:ℝ)/2))

theorem heat_power (d : ℕ) (hp : 0 < p) (ht : 0 < t) :
    moment volume p (heat d t) =
      heatConstant d p * ENNReal.ofReal t ^ ((d:ℝ)*(1-p)/2) := by
  rw [heatConstant,ENNReal.ofReal_rpow_of_pos ht,← ENNReal.ofReal_mul (by positivity),
    show (d:ℝ)*(1-p)/2 = -(d:ℝ)*(p-1)/2 by ring]
  simpa only [moment,heat,Real.eNorm_of_nonneg (LevySHE.heat_pos _ ht _).le,sub_zero] using
    LevySHE.heat_power_mass hp ht (0 : Space d)

end BJ2026
