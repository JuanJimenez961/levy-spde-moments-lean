module

public import BJ2026.CovarianceScaling

/-!
# The difference of two spatial points and the autocorrelation of a cutoff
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

variable {b₀ : Space d → ℝ} {u₀ : 𝓢(Space d,ℂ)} {ζ : Space d}

def testLaw (k : Space d → ℝ) : Measure (Space d) := spatialLaw (fun x => ‖k x‖ₑ)

theorem gap_density (hk : Measurable k) :
    ((testLaw k).prod (testLaw k)).map (gap 0) = volume.withDensity (auto k) := by
  refine Measure.ext_of_lintegral _ fun F hf => ?_
  rw [lintegral_map hf (gap_meas 0),testLaw,spatialLaw,prod_withDensity hk.eNorm hk.eNorm,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable
      (fun p : Space d × Space d => ‖k p.1‖ₑ * ‖k p.2‖ₑ) from
      (hk.eNorm.comp measurable_fst).mul (hk.eNorm.comp measurable_snd))
      (show Measurable (fun p => F (gap 0 p)) from hf.comp (gap_meas _)),
    lintegral_withDensity_eq_lintegral_mul _ (auto_meas hk) hf]
  have hm : Measurable (fun p : Space d × Space d =>
      ‖k p.1‖ₑ * ‖k p.2‖ₑ * F (gap 0 p)) :=
    ((hk.eNorm.comp measurable_fst).mul (hk.eNorm.comp measurable_snd)).mul (hf.comp (gap_meas 0))
  have hm' : Measurable (fun p : Space d × Space d =>
      ‖k p.1‖ₑ * ‖k (p.1+p.2)‖ₑ * F p.2) :=
    ((hk.eNorm.comp measurable_fst).mul (hk.eNorm.comp (measurable_fst.add measurable_snd))).mul
      (hf.comp measurable_snd)
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ z, ‖k x‖ₑ * ‖k (x+z)‖ₑ * F z := by
      refine lintegral_congr fun x => ?_
      rw [← lintegral_add_right_eq_self _ x]
      simp only [gap,zero_sub,add_comm _ x,neg_add_cancel_left]
    _ = ∫⁻ z, ∫⁻ x, ‖k x‖ₑ * ‖k (x+z)‖ₑ * F z := lintegral_lintegral_swap hm'.aemeasurable
    _ = _ := lintegral_congr fun z => lintegral_mul_const _ (hk.eNorm.mul
      (hk.eNorm.comp (measurable_id.add_const z)))

theorem testLaw_rapid (he : ⇑u₀ = complexify k) (hk : Measurable k) :
    RapidMeasure (testLaw k) := by
  refine rapidMeasure_of_pow fun n => ?_
  rw [testLaw,spatialLaw,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun x => ‖k x‖ₑ) from hk.eNorm) (show Measurable (fun x : Space d => ‖x‖ₑ ^ n) from
      measurable_id.eNorm.pow_const n)]
  have hi := (u₀.integrable_pow_mul volume n).hasFiniteIntegral
  rw [hasFiniteIntegral_def] at hi
  refine ne_top_of_le_ne_top hi.ne (le_of_eq (lintegral_congr fun x => ?_))
  simp only [Pi.mul_apply]
  rw [he,complexify,Complex.norm_real,Real.eNorm_of_nonneg (show 0 ≤ ‖x‖^n * ‖k x‖ by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
    ofReal_norm,mul_comm]

theorem testLaw_ft (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) :
    measureFT (testLaw k) = ⇑(𝓕 u₀ : 𝓢(Space d,ℂ)) := by
  rw [testLaw,measureFT_density hk hn,fourier_coe,he]

theorem testLaw_finite (A : A1 κ h f) (hp : ∀ x, 0 ≤ κ x)
    (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) :
    spatialCost (testLaw k) κ ≠ ∞ := by
  have hr := testLaw_rapid he hk
  let _ := hr.finite
  rw [spatialCost,spatial_power hr A.a hp,spectralPower,testLaw_ft he hk hn]
  obtain ⟨_,hg,_⟩ := schwartzConvolution A.a A.b u₀
  exact (power2_finite hg.aestronglyMeasurable).mpr hg

def autoTest (u : 𝓢(Space d,ℂ)) := schwartzSq (𝓕 u)

theorem autoTest_fourier (u : 𝓢(Space d,ℂ)) (x : Space d) :
    𝓕 (autoTest u) x = ∫ y, u (y-x) * conj (u y) := by
  rw [← correlation_formula u.integrable (u.memLp 2),fourier_coe,Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [autoTest]
  rw [schwartzSq_apply,fourier_coe,Circle.smul_def,smul_eq_mul,real_inner_comm]
  rfl

theorem autoTest_real (he : ⇑u₀ = complexify k) (hn : ∀ x, 0 ≤ k x) (x : Space d) :
    auto k x ≠ ∞ ∧ 𝓕 (autoTest u₀) x = (↑(auto k x).toReal : ℂ) := by
  have hp (z) : onPositiveAxis (u₀ z) := by rw [he]; exact onPositiveAxis.real (hn _)
  have hi : Integrable (fun y => u₀ (y-x) * conj (u₀ y)) volume := by
    have hc : MemLp (fun y => conj (u₀ y)) 2 volume := (u₀.memLp 2 volume).mono
      (Complex.continuous_conj.comp u₀.continuous).aestronglyMeasurable
      (ae_of_all _ fun _ => by simp)
    exact ((u₀.memLp 2 volume).comp_measurePreserving
      (measurePreserving_sub_right volume x)).integrable_mul hc
  have hr (y) := (hp (y-x)).mul (hp y).conjugate
  have ha : ‖𝓕 (autoTest u₀) x‖ₑ = auto k x := by
    rw [autoTest_fourier,positive_integral_enorm hr hi]
    have h₀ := auto_sub k x 0
    simp only [sub_zero] at h₀
    rw [← h₀]
    simp only [he,complexify,← ofReal_norm,norm_mul,RCLike.norm_conj,Complex.norm_real,
      ENNReal.ofReal_mul (norm_nonneg _)]
  refine ⟨ha.symm.trans_ne eNorm_ne_top,?_⟩
  rw [← ha,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),autoTest_fourier,
    positive_integral_norm hr,positive_integral hr]

theorem autoTest_shift (he : ⇑u₀ = complexify k) (hn : ∀ x, 0 ≤ k x) (ζ x : Space d) :
    𝓕 (shiftTest ζ (autoTest u₀)) x = conj (phase x ζ) * (↑(auto k x).toReal : ℂ) := by
  rw [fourier_coe]
  have e : ⇑(shiftTest ζ (autoTest u₀)) = fun y => autoTest u₀ (y - -ζ) := by
    simp only [sub_neg_eq_add]
    rfl
  rw [e,ft_translate,← fourier_coe,(autoTest_real he hn x).2,phase_neg,phase_symm]

end BJ2026
