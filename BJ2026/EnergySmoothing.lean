module

public import BJ2026.DoubleBump

/-!
# The physical and spectral energies after smoothing with a positive Schwartz test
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

structure PositiveSpectrum (k Q : Space d → ℝ) : Prop where
  pair : SpectralPair k (complexify Q)
  meas : Measurable Q
  growth : tempered Q
  kernel : ∀ x, 0 ≤ k x
  symbol : ∀ x, 0 ≤ Q x

theorem A1.covSpectrum (A : A1 κ h f) :
    PositiveSpectrum f (fun x => ‖h x‖^2) :=
  ⟨A.c,A.b.1,A.b,A.pos,fun _ => sq_nonneg _⟩

theorem A2.rootSpectrum (B : A2 κ h f) (A : A1 κ h f) :
    PositiveSpectrum κ (fun x => ‖h x‖) := by
  have he : complexify (fun x => ‖h x‖) = h := funext B.spectral
  obtain ⟨hm,l,hl,hi⟩ := A.a.symbol
  exact ⟨by rw [he]; exact A.a,hm.norm,⟨hm.norm,l,hl,by simpa using hi⟩,B.nonneg,fun _ => norm_nonneg _⟩

theorem PositiveSpectrum.inverse (A : PositiveSpectrum k Q) (u : 𝓢(Space d,ℂ)) :
    (∫ x, u x * (k x : ℂ)) = ∫ ξ, 𝓕⁻ u ξ ∂testLaw Q := by
  rw [A.pair.eq.inverse,testLaw,spatialLaw,integral_withDensity_eq_integral_toReal_smul
    A.meas.eNorm (ae_of_all _ fun _ => eNorm_lt_top)]
  simp only [Real.eNorm_of_nonneg (A.symbol _),ENNReal.toReal_ofReal (A.symbol _),
    Complex.real_smul,complexify,mul_comm]

theorem PositiveSpectrum.shift (A : PositiveSpectrum k Q) (x : Space d)
    (hu : ∀ w, onPositiveAxis (u₀ w)) :
    (∫ ξ, phase x ξ * 𝓕⁻ u₀ ξ ∂testLaw Q).re = ∫ v, k v * ‖u₀ (v+x)‖ := by
  have h := A.inverse (shiftTest x u₀)
  simp only [shiftTest_apply,inverse_shift] at h
  rw [← h]
  have he (v : Space d) : u₀ (v+x) * (k v : ℂ) =
      (((k v * ‖u₀ (v+x)‖ : ℝ)) : ℂ) := by
    rw [Complex.ofReal_mul,hu,mul_comm]
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem PositiveSpectrum.smooth (A : PositiveSpectrum k Q) (x : Space d)
    (hu : ∀ w, onPositiveAxis (u₀ w)) :
    (∫⁻ w, ‖u₀ w‖ₑ * ‖k (w-x)‖ₑ) =
      ENNReal.ofReal (∫ ξ, phase x ξ * 𝓕⁻ u₀ ξ ∂testLaw Q).re := by
  have hi : Integrable (fun v => k v * ‖u₀ (v+x)‖) := by
    simpa only [Real.norm_of_nonneg (A.kernel _),shiftTest_apply] using
      A.pair.kernel.test (shiftTest x u₀)
  rw [A.shift x hu,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg (A.kernel _) (norm_nonneg _)),
    ← lintegral_add_right_eq_self _ x]
  simp only [add_sub_cancel_right,ENNReal.ofReal_mul (A.kernel _),ofReal_norm,
    Real.eNorm_of_nonneg (A.kernel _),mul_comm]

def kernelPair (k : Space d → ℝ) (μ : Measure (Space d)) :=
  pairMass μ (fun y => ‖k y‖ₑ)

theorem PositiveSpectrum.smoothing (A : PositiveSpectrum k Q) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (hu : ∀ w, onPositiveAxis (u₀ w))
    (hv : ∀ ξ, onPositiveAxis (𝓕⁻ u₀ ξ)) :
    (∫⁻ w, ‖u₀ w‖ₑ * kernelPair k μ w) =
      ∫⁻ ξ, ‖measureFT μ ξ‖ₑ ^ (2:ℝ) * ‖𝓕⁻ u₀ ξ‖ₑ ∂testLaw Q := by
  have hτ := A.growth.testLaw
  let _ := temperate_sigmaFinite hτ
  have hj := smoothing_integrable μ hτ u₀
  have hl : Integrable (fun p => ∫ ξ, smoothingTest u₀ p ξ ∂testLaw Q) (μ.prod μ) :=
    hj.integral_prod_left
  have he (w : Space d) : ‖u₀ w‖ₑ * kernelPair k μ w =
      ∫⁻ p, ‖u₀ w‖ₑ * ‖k (w-(p.1-p.2))‖ₑ ∂μ.prod μ :=
    (lintegral_const_mul _ (show Measurable (fun p : Space d × Space d =>
      ‖k (w-(p.1-p.2))‖ₑ) from A.pair.kernel.1.eNorm.comp
        (measurable_const.sub (measurable_fst.sub measurable_snd)))).symm
  have hm : Measurable (Function.uncurry fun w (p : Space d × Space d) =>
      ‖u₀ w‖ₑ * ‖k (w-(p.1-p.2))‖ₑ) :=
    (u₀.continuous.measurable.comp measurable_fst).eNorm.mul (A.pair.kernel.1.eNorm.comp
      (measurable_fst.sub (measurable_snd.fst.sub measurable_snd.snd)))
  have hn : ∀ᵐ p ∂μ.prod μ, 0 ≤ RCLike.re (∫ ξ, smoothingTest u₀ p ξ ∂testLaw Q) := by
    refine ae_of_all _ fun p => ?_
    change 0 ≤ (∫ ξ, phase (p.1-p.2) ξ * 𝓕⁻ u₀ ξ ∂testLaw Q).re
    rw [A.shift _ hu]
    exact integral_nonneg fun _ => mul_nonneg (A.kernel _) (norm_nonneg _)
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [A.smooth _ hu]
  change (∫⁻ p, ENNReal.ofReal (RCLike.re (∫ ξ, smoothingTest u₀ p ξ ∂testLaw Q)) ∂μ.prod μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hl.re hn,integral_re hl,integral_integral_swap hj]
  have hi : Integrable (fun ξ => ∫ p, smoothingTest u₀ p ξ ∂μ.prod μ) (testLaw Q) :=
    hj.integral_prod_right
  have hx (ξ) : RCLike.re (∫ p, smoothingTest u₀ p ξ ∂μ.prod μ) =
      ‖measureFT μ ξ‖^2 * ‖𝓕⁻ u₀ ξ‖ := by
    rw [smoothing_average,← Complex.ofReal_re (‖measureFT μ ξ‖^2 * ‖𝓕⁻ u₀ ξ‖),
      Complex.ofReal_mul,hv]
    rfl
  rw [← integral_re hi,ofReal_integral_eq_lintegral_ofReal hi.re
    (ae_of_all _ fun ξ => le_trans (by positivity) (hx ξ).ge)]
  exact lintegral_congr fun ξ => by
    rw [hx,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm,ofReal_norm,ENNReal.rpow_two]

end BJ2026
