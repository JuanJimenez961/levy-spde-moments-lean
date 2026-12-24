module

public import BJ2026.QuadraticDilation

/-!
# The real quadratic form and reduction to nonnegative functions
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

variable {J : Space d → Space d → ℝ≥0∞}

def realForm (K : Space d → Space d → ℝ) (g : Space d → ℝ) (z : Space d × Space d) :=
  g z.1 * g z.2 * K z.1 z.2

def realRayleigh (K : Space d → Space d → ℝ) : ℝ≥0∞ :=
  ⨆ (g : Space d → ℝ) (_ : Measurable g) (_ : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1),
    ENNReal.ofReal (∫ z, realForm K g z ∂volume.prod volume)

def positiveKernel (K : Space d → Space d → ℝ) (x y : Space d) := ENNReal.ofReal (K x y)

variable {K : Space d → Space d → ℝ} {g : Space d → ℝ}

theorem positiveKernel_meas (hm : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (positiveKernel K)) :=
  hm.ennreal_ofReal

theorem realForm_meas (hm : Measurable (Function.uncurry K)) (hg : Measurable g) :
    Measurable (realForm K g) :=
  ((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul hm

theorem realForm_energy (hm : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
    (hg : Measurable g) :
    (∫⁻ z, ‖realForm K g z‖ₑ ∂volume.prod volume) =
      pairing volume (fun x => ‖g x‖ₑ) (walk volume (positiveKernel K) (fun x => ‖g x‖ₑ)) := by
  rw [lintegral_prod _ (realForm_meas hm hg).eNorm.aemeasurable,
    pairing_walk_integral (positiveKernel_meas hm) hg.eNorm]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [realForm,eNorm_mul,eNorm_mul,Real.eNorm_of_nonneg (hn _ _)]
  rfl

theorem realForm_norm (hg : (∫⁻ x, ‖g x‖ₑ ^ 2) = 1) :
    pairing volume (fun x => ‖g x‖ₑ) (fun x => ‖g x‖ₑ) = 1 := by
  simpa only [pairing,sq] using hg

theorem realForm_integrable (hm : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
    (hi : unitRayleigh volume (positiveKernel K) ≠ ∞) (hg : Measurable g)
    (hu : (∫⁻ x, ‖g x‖ₑ ^ 2) = 1) : Integrable (realForm K g) (volume.prod volume) := by
  refine ⟨(realForm_meas hm hg).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [realForm_energy hm hn hg]
  exact (unitRayleigh_test _ hg.eNorm (fun x => eNorm_ne_top) (realForm_norm hu)).trans_lt
    (lt_top_iff_ne_top.mpr hi)

theorem realRayleigh_eq (hm : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
    (hi : unitRayleigh volume (positiveKernel K) ≠ ∞) :
    realRayleigh K = unitRayleigh volume (positiveKernel K) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun g => iSup_le fun hg => iSup_le fun hu => ?_
    refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
    rw [realForm_energy hm hn hg]
    exact unitRayleigh_test _ hg.eNorm (fun _ => eNorm_ne_top) (realForm_norm hu)
  refine iSup_le fun F => iSup_le fun hf => iSup_le fun hF => iSup_le fun hu => ?_
  let g (x : Space d) := (F x).toReal
  have hg : Measurable g := hf.ennreal_toReal
  have hp : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have he (x : Space d) : ‖g x‖ₑ = F x :=
    (Real.eNorm_of_nonneg (hp x)).trans (ENNReal.ofReal_toReal (hF x))
  have hv : (∫⁻ x, ‖g x‖ₑ ^ 2) = 1 := by simp only [he,sq]; exact hu
  refine le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hv ?_))
  have h₀ (z) : 0 ≤ realForm K g z := mul_nonneg (mul_nonneg (hp _) (hp _)) (hn _ _)
  rw [ofReal_integral_eq_lintegral_ofReal (realForm_integrable hm hn hi hg hv)
    (ae_of_all _ h₀)]
  have h := realForm_energy hm hn hg
  simp only [he,Real.eNorm_of_nonneg (h₀ _)] at h
  exact h.ge

end BJ2026
