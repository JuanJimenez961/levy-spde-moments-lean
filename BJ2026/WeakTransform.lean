module

public import BJ2026.Tempered

/-!
# The L² criterion for a distributional Fourier transform

Section 2 and Appendix A. Pairings with smooth functions are bilinear.
The extended Plancherel formula covers infinite energy on both sides.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {f g : Space d → ℂ}

structure WeakTransform (f g : Space d → ℂ) : Prop where
  left : LocallyIntegrable f volume
  right : LocallyIntegrable g volume
  test (φ : 𝓢(Space d, ℂ)) : (∫ x, 𝓕 φ x * f x) = ∫ x, φ x * g x

theorem schwartz_unique (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (ht : ∀ φ : 𝓢(Space d,ℂ), (∫ x, φ x * f x) = ∫ x, φ x * g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro u hu hcu
  let φ := (hcu.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu)
  simpa [Complex.real_smul,φ] using ht φ

theorem WeakTransform.inverse (h : WeakTransform f g) (φ : 𝓢(Space d,ℂ)) :
    (∫ x, φ x * f x) = ∫ x, 𝓕⁻ φ x * g x := by
  simpa only [fourier_fourierInv_eq] using h.test (𝓕⁻ φ)

theorem WeakTransform.fromLp (u : L2Space d) :
    WeakTransform u (𝓕 u : L2Space d) := by
  refine ⟨(Lp.memLp u).locallyIntegrable (by norm_num),
    (Lp.memLp (𝓕 u : L2Space d)).locallyIntegrable (by norm_num),fun φ => ?_⟩
  have e := congrArg (fun U : 𝓢'(Space d,ℂ) => U φ) (Lp.fourier_toTemperedDistribution_eq u)
  simpa only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using e

theorem WeakTransform.forward (h : WeakTransform f g) (hf : MemLp f 2) :
    ⇑(𝓕 (hf.toLp f) : L2Space d) =ᵐ[volume] g := by
  have hi := WeakTransform.fromLp (hf.toLp f)
  apply schwartz_unique hi.right h.right
  intro φ
  rw [← hi.test,← h.test]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

theorem WeakTransform.backward (h : WeakTransform f g) (hg : MemLp g 2) :
    ⇑(𝓕⁻ (hg.toLp g) : L2Space d) =ᵐ[volume] f := by
  have hi := WeakTransform.fromLp (𝓕⁻ (hg.toLp g))
  rw [fourier_fourierInv_eq] at hi
  apply schwartz_unique hi.left h.left
  intro φ
  rw [hi.inverse,h.inverse]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [hx])

theorem WeakTransform.memLp (h : WeakTransform f g) : MemLp f 2 ↔ MemLp g 2 :=
  ⟨fun hf => MemLp.ae_eq (h.forward hf) (Lp.memLp _),
   fun hg => MemLp.ae_eq (h.backward hg) (Lp.memLp _)⟩

theorem WeakTransform.plancherel (h : WeakTransform f g) (hf : MemLp f 2) (hg : MemLp g 2) :
    𝓕 (hf.toLp f) = hg.toLp g :=
  Lp.ext ((h.forward hf).trans hg.coeFn_toLp.symm)

def power2 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (u : α → E) := ∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂μ

theorem power2_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {u : α → E} (hu : AEStronglyMeasurable u μ) :
    power2 μ u = eLpNorm u 2 μ ^ (2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hu,
    ← ENNReal.rpow_mul]
  norm_num [power2]

theorem WeakTransform.energy (h : WeakTransform f g) :
    power2 volume f = power2 volume g := by
  rw [power2_eq h.left.aestronglyMeasurable,power2_eq h.right.aestronglyMeasurable]
  by_cases hf : MemLp f 2 volume
  · have hg := h.memLp.mp hf
    rw [← Lp.eNorm_toLp hf,← Lp.eNorm_toLp hg,← h.plancherel hf hg,
      ← ofReal_norm,← ofReal_norm,Lp.norm_fourier_eq]
  · have hg := mt h.memLp.mpr hf
    have ht {u : Space d → ℂ} (hn : ¬MemLp u 2 volume) :
        eLpNorm u 2 volume = ∞ :=
      top_unique (not_lt.mp hn)
    rw [ht hf,ht hg]

end BJ2026
