module

public import BJ2026.SpectralProcess

/-!
# Complexification of the deterministic isometry
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {u v : A → ℂ} {X Y : B → ℂ} {c : ℝ}

theorem memLp_from_parts (hr : MemLp (fun x => (u x).re) 2 μ)
    (hi : MemLp (fun x => (u x).im) 2 μ) : MemLp u 2 μ := by
  have e : u = (fun x => ((u x).re : ℂ)) + (fun x => ((u x).im : ℂ) * Complex.I) :=
    funext fun _ => (Complex.re_add_im _).symm
  exact e ▸ hr.ofReal.add (hi.ofReal.mul_const Complex.I)

theorem complex_pair_integrable (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => u x * conj (v x)) μ := by
  have h : MemLp (fun x => conj (v x)) 2 μ :=
    hv.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ (fun x => by simp))
  exact hu.integrable_mul h

theorem re_pair (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * conj (v x) ∂μ).re = (∫ x, (u x).re * (v x).re ∂μ) +
      (∫ x, (u x).im * (v x).im ∂μ) := by
  have e : (∫ x, (u x * conj (v x)).re ∂μ) = (∫ x, u x * conj (v x) ∂μ).re :=
    integral_re (complex_pair_integrable hu hv)
  rw [← e]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  exact integral_add (hu.re.integrable_mul hv.re) (hu.im.integrable_mul hv.im)

theorem im_pair (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * conj (v x) ∂μ).im = (∫ x, (u x).im * (v x).re ∂μ) -
      (∫ x, (u x).re * (v x).im ∂μ) := by
  have e : (∫ x, (u x * conj (v x)).im ∂μ) = (∫ x, u x * conj (v x) ∂μ).im :=
    integral_im (complex_pair_integrable hu hv)
  rw [← e]
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re,mul_neg,neg_add_eq_sub]
  exact integral_sub (hu.im.integrable_mul hv.re) (hu.re.integrable_mul hv.im)

theorem complex_pair (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hx : MemLp X 2 ν)
    (hy : MemLp Y 2 ν)
    (rr : (∫ z, (X z).re * (Y z).re ∂ν) = c * ∫ x, (u x).re * (v x).re ∂μ)
    (ri : (∫ z, (X z).re * (Y z).im ∂ν) = c * ∫ x, (u x).re * (v x).im ∂μ)
    (ir : (∫ z, (X z).im * (Y z).re ∂ν) = c * ∫ x, (u x).im * (v x).re ∂μ)
    (ii : (∫ z, (X z).im * (Y z).im ∂ν) = c * ∫ x, (u x).im * (v x).im ∂μ) :
    (∫ z, X z * conj (Y z) ∂ν) = (c : ℂ) * ∫ x, u x * conj (v x) ∂μ := by
  apply Complex.ext
  · rw [re_pair hx hy,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,re_pair hu hv,rr,ii,mul_add]
  rw [im_pair hx hy,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,im_pair hu hv,ri,ir,mul_sub]

theorem complex_norm_pair (μ : Measure A) (u : A → ℂ) :
    (∫ x, u x * conj (u x) ∂μ) = (↑(∫ x, ‖u x‖ ^ 2 ∂μ) : ℂ) := by
  simp only [← integral_complex_ofReal,Complex.mul_conj',Complex.ofReal_pow]

end BJ2026
