module

public import BJ2026.Polarization

/-!
# The mixed identity under finite energies of the two absolute values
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

theorem PositiveInput.mono (T : PositiveInput k f₁) (hk : Measurable k)
    (hm : Measurable f₂) (hn : ∀ x, 0 ≤ f₂ x) (hl : ∀ x, f₂ x ≤ f₁ x) :
    PositiveInput k f₂ := by
  refine ⟨hm,T.integrable.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_),hn,?_⟩
  · rw [Real.norm_of_nonneg (hn _)]
    exact hl _
  have h := T.finite
  rw [kernelPair_prod hk T.meas] at h
  rw [kernelPair_prod hk hm]
  refine ne_top_of_le_ne_top h <| lintegral_mono fun p => ?_
  simp only [Real.eNorm_of_nonneg (hn _),Real.eNorm_of_nonneg (T.pos _)]
  exact mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal (hl _))
    (ENNReal.ofReal_le_ofReal (hl _))) _

theorem energy_real_extend (hk : Measurable k)
    (P : ∀ g, PositiveInput k g → EnergyPair k Q (complexify g) ψ)
    (T : PositiveInput k f₁) (hm : Measurable f) (hl : ∀ x, |f x| ≤ f₁ x) :
    EnergyPair k Q (complexify f) ψ := by
  have hp := T.mono hk (hm.max (measurable_const (a := (0:ℝ)))) (fun _ => le_max_right _ _)
    (fun x => max_le ((le_abs_self _).trans (hl x)) (T.pos x))
  have hn := T.mono hk (hm.neg.max (measurable_const (a := (0:ℝ)))) (fun _ => le_max_right _ _)
    (fun x => max_le ((neg_le_abs _).trans (hl x)) (T.pos x))
  have h := (P _ hp).add_left ((P _ hn).scale_left (-1))
    (complexify_integrable hp.integrable) ((complexify_integrable hn.integrable).const_mul (-1))
  convert h using 1
  funext x
  simp only [complexify,Pi.add_apply,Pi.neg_apply,neg_one_mul,← sub_eq_add_neg,← Complex.ofReal_sub]
  congr 1
  cases le_total 0 (f x) with
  | inl h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  | inr h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem energy_complex_extend (hk : Measurable k)
    (P : ∀ g, PositiveInput k g → EnergyPair k Q (complexify g) ψ)
    (hm : Measurable φ) (hi : Integrable φ) (hf : kernelPair k (testLaw (fun x => ‖φ x‖)) 0 ≠ ∞) :
    EnergyPair k Q φ ψ := by
  have T : PositiveInput k (fun x => ‖φ x‖) := ⟨hm.norm,hi.norm,fun _ => norm_nonneg _,hf⟩
  have hr := energy_real_extend hk P T (Complex.continuous_re.measurable.comp hm)
    (fun _ => Complex.abs_re_le_norm _)
  have hj := energy_real_extend hk P T (Complex.continuous_im.measurable.comp hm)
    (fun _ => Complex.abs_im_le_norm _)
  have h := hr.add_left (hj.scale_left Complex.I) (complexify_integrable hi.re)
    ((complexify_integrable hi.im).const_mul _)
  convert h using 1
  funext x
  simp only [Pi.add_apply,complexify,Function.comp_apply]
  rw [mul_comm,Complex.re_add_im]

/-- Spatial and Fourier products are absolutely integrable. The diagonal
energy bounds are imposed only on the moduli, with no boundedness or
smoothness assumption on the complex functions. -/
theorem PositiveSpectrum.complex_energy (A : PositiveSpectrum k Q) (he : Function.Even k)
    (hm : Measurable φ) (hi : Integrable φ) (hf : kernelPair k (testLaw (fun x => ‖φ x‖)) 0 ≠ ∞)
    (gm : Measurable ψ) (gi : Integrable ψ) (gf : kernelPair k (testLaw (fun x => ‖ψ x‖)) 0 ≠ ∞) :
    EnergyPair k Q φ ψ := by
  refine energy_complex_extend A.pair.kernel.1 (fun f hf' => ?_) hm hi hf
  apply EnergyPair.symm _ he
  exact energy_complex_extend A.pair.kernel.1 (fun g hg => hg.cross hf' A he) gm gi gf

end BJ2026
