module

public import BJ2026.SpatialRepresentative

/-!
# Compact approximate identities with a nonnegative Fourier transform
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

theorem auto_outside (h₀ : ∀ y, R ≤ ‖y‖ → k y = 0)
    (hx : 2*R ≤ ‖x‖) : auto k x = 0 := by
  rw [auto,lintegral_eq_zero_of_ae_eq_zero]
  refine ae_of_all _ fun y => ?_
  by_cases hy : R ≤ ‖y‖
  · simp [h₀ _ hy]
  have h₁ : R ≤ ‖y+x‖ := by
    have h := norm_sub_le (y+x) y
    rw [add_sub_cancel_left] at h
    linarith
  simp [h₀ _ h₁]

theorem doubleBump_exists (d : ℕ) :
    ∃ u : 𝓢(Space d,ℂ), (∀ x, onPositiveAxis (u x)) ∧
      (∀ x, 2 ≤ ‖x‖ → u x = 0) ∧ (∀ x, onPositiveAxis (𝓕⁻ u x)) ∧ 𝓕⁻ u 0 = 1 := by
  obtain ⟨b,hb,hi,hs⟩ := smallBump (ball_mem_nhds (0:Space d) zero_lt_one)
  let k (x) := ‖b x‖
  have he : ⇑b = complexify k := funext hb
  have hn (x) : 0 ≤ k x := norm_nonneg _
  have h₀ (x) (hx : 1 ≤ ‖x‖) : k x = 0 := by
    have hh : b x = 0 := by
      by_contra hz
      exact hx.not_gt (mem_ball_zero_iff.mp (hs hz))
    simp [k,hh]
  refine ⟨𝓕 (autoTest b),fun x => ?_,fun x hx => ?_,fun x => ?_,?_⟩
  · rw [(autoTest_real he hn _).2]
    exact onPositiveAxis.real ENNReal.toReal_nonneg
  · rw [(autoTest_real he hn _).2,auto_outside h₀ (by linarith : 2*1 ≤ ‖x‖)]
    simp
  · rw [fourierInv_fourier_eq,autoTest,schwartzSq_apply]
    exact onPositiveAxis.real (sq_nonneg _)
  · rw [fourierInv_fourier_eq,autoTest,schwartzSq_apply,fourier_coe,he,massFT_zero,integral_complex_ofReal,show (∫ x, k x) = 1 from hi]
    simp

def dilationIndex (n : ℕ) := (n:ℝ)+1

theorem dilationIndex_pos (n : ℕ) : 0 < dilationIndex n := by unfold dilationIndex; positivity

def massDilation (u : 𝓢(Space d,ℂ)) (n : ℕ) : 𝓢(Space d,ℂ) :=
  (↑(dilationIndex n ^ d : ℝ) : ℂ) • scaleTest (dilationIndex_pos n) u

theorem massDilation_inverse (u : 𝓢(Space d,ℂ)) (n : ℕ) (x : Space d) :
    𝓕⁻ (massDilation u n) x = 𝓕⁻ u ((dilationIndex n)⁻¹ • x) := by
  have hp : (↑(dilationIndex n ^ d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero d (dilationIndex_pos n).ne'
  rw [massDilation,fourierInv_smul,smul_apply,smul_eq_mul,
    fourierInv_coe,fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
  change (↑(dilationIndex n ^ d : ℝ) : ℂ) *
    𝓕 (fun y => u (dilationIndex n • y)) (-x) = _
  rw [fourier_dilate (dilationIndex_pos n),smul_neg,mul_inv_cancel_left₀ hp]

theorem massDilation_support (h₀ : ∀ x, 2 ≤ ‖x‖ → u₀ x = 0)
    {D : Set (Space d)} (hD : D ∈ 𝓝 (0 : Space d)) :
    ∀ᶠ n in atTop, Function.support (massDilation u₀ n) ⊆ D := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hD
  have ht : Tendsto dilationIndex atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ (n:ℝ)+1))
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2/ε))] with n hn x hx
  refine he (mem_ball_zero_iff.mpr ?_)
  by_contra! h
  have he' : 2 ≤ ‖dilationIndex n • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (dilationIndex_pos n).le]
    exact ((div_le_iff₀ hε).mp hn).trans (mul_le_mul_of_nonneg_left h (dilationIndex_pos n).le)
  exact hx (by simp [massDilation,h₀ _ he'])

structure DoubleBump (u : ℕ → 𝓢(Space d,ℂ)) : Prop where
  axis : ∀ n x, onPositiveAxis (u n x)
  freq : ∀ n x, onPositiveAxis (𝓕⁻ (u n) x)
  mass : ∀ n, (∫ x, ‖u n x‖) = 1
  limit : ∀ x, Tendsto (fun n => 𝓕⁻ (u n) x) atTop (𝓝 1)
  support : ∀ D ∈ 𝓝 (0:Space d), ∀ᶠ n in atTop, Function.support (u n) ⊆ D

theorem doubleBump (d : ℕ) : ∃ u : ℕ → 𝓢(Space d,ℂ), DoubleBump u := by
  obtain ⟨u,hu,hc,hf,he⟩ := doubleBump_exists d
  have ha (n x) : onPositiveAxis (massDilation u n x) := by
    rw [massDilation,smul_apply,smul_eq_mul,scaleTest_apply]
    exact (onPositiveAxis.real (pow_nonneg (dilationIndex_pos _).le _)).mul (hu _)
  refine ⟨massDilation u,ha,fun n x => ?_,fun n => ?_,fun x => ?_,fun _ => massDilation_support hc⟩
  · rw [massDilation_inverse]
    exact hf _
  · have h₀ := (massDilation_inverse u n 0).trans (by rw [smul_zero,he])
    rw [fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_zero,← massFT_volume,massFT] at h₀
    simp only [phase,inner_zero_right,neg_zero,AddChar.map_zero_eq_one,Circle.coe_one,one_mul] at h₀
    exact Complex.ofReal_injective (by rw [positive_integral (ha n),h₀,Complex.ofReal_one])
  · simp only [massDilation_inverse]
    have ht : Tendsto (fun n => (dilationIndex n)⁻¹ • x) atTop (𝓝 0) := by
      simpa only [one_div,zero_smul,dilationIndex] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    rw [← he]
    exact (𝓕⁻ u : 𝓢(Space d,ℂ)).continuous.continuousAt.tendsto.comp ht

theorem DoubleBump.enorm {u : ℕ → 𝓢(Space d,ℂ)} (b : DoubleBump u) (n) :
    (∫⁻ x, ‖u n x‖ₑ) = 1 := by
  have he := ofReal_integral_eq_lintegral_ofReal ((u n).integrable (μ := volume)).norm
    (ae_of_all _ fun _ => norm_nonneg _)
  simpa only [ofReal_norm,b.mass,ENNReal.ofReal_one] using he.symm

end BJ2026
