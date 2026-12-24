module

public import BJ2026.LaplaceLag
public import BJ2026.IterationSpectrum

/-!
# Removing a time lag from the frequency recursion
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

def symbolDensity (h : Space d → ℂ) (ξ : Space d) := ‖h ξ‖ₑ ^ (2:ℝ)

def resolvent (G : Kernel ℝ (Space d)) (β : ℝ) (u : Space d) :=
  laplace dt β (fun t => ‖measureFT (G t) u‖ₑ ^ (2:ℝ))

def spectralStep (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (β : ℝ)
    (F : Space d → ℝ≥0∞) (ζ : Space d) :=
  ∫⁻ ξ, resolvent G β (ξ+ζ) * symbolDensity h ξ * F (ξ+ζ)

def Qterm (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (β : ℝ) (n : ℕ) :=
  ((spectralStep G h β)^[n] (fun _ => 1)) 0

theorem symbolDensity_meas (hh : Measurable h) : Measurable (symbolDensity h) :=
  hh.eNorm.pow_const _

variable [IsSFiniteKernel G]

theorem resolvent_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (β : ℝ) :
    Measurable (resolvent G β) :=
  (((expo_meas _).comp measurable_snd).mul
    (((ft_kernel_meas G).comp measurable_swap).eNorm.pow_const (2:ℝ))).lintegral_prod_right'

theorem spectralStep_meas (hh : Measurable h) (hf : Measurable F) :
    Measurable (spectralStep G h β F) :=
  ((((resolvent_meas G β).comp (measurable_snd.add measurable_fst)).mul
    ((symbolDensity_meas hh).comp measurable_snd)).mul
      (hf.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'

theorem laplace_freqWeight (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (h : Space d → ℂ) (β : ℝ) (ζ ξ : Space d) :
    laplace dt β (fun t => freqWeight (G t) h ζ ξ) =
      resolvent G β (ξ+ζ) * symbolDensity h ξ := by
  have h₁ : Measurable (fun t => ‖measureFT (G t) (ξ+ζ)‖ₑ ^ (2:ℝ)) :=
    ((ft_kernel_meas G).comp measurable_prodMk_right).eNorm.pow_const _
  simp only [freqWeight,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact laplace_mul β h₁ _

theorem laplace_layer [SFinite τ] (hh : Measurable h) (hf : Measurable F) (β : ℝ) :
    laplace dt β (fun r => ∫⁻ ζ, ∫⁻ ξ,
      freqWeight (G r) h ζ ξ * F (ξ+ζ) ∂volume ∂τ) =
    ∫⁻ ζ, spectralStep G h β F ζ ∂τ := by
  have hm : Measurable (fun z : (ℝ × Space d) × Space d =>
      freqWeight (G z.1.1) h z.1.2 z.2 * F (z.2+z.1.2)) :=
    (freqWeight_meas hh measurable_fst.fst measurable_fst.snd measurable_snd).mul
      (hf.comp (measurable_snd.add measurable_fst.snd))
  have h1 : Measurable (Function.uncurry fun r ζ =>
      ∫⁻ ξ, freqWeight (G r) h ζ ξ * F (ξ+ζ)) := hm.lintegral_prod_right'
  rw [laplace_integral h1]
  refine lintegral_congr fun ζ => ?_
  have h2 : Measurable (Function.uncurry fun r ξ => freqWeight (G r) h ζ ξ * F (ξ+ζ)) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [laplace_integral h2]
  refine lintegral_congr fun ξ => ?_
  have h3 : Measurable (fun t => freqWeight (G t) h ζ ξ) :=
    freqWeight_meas hh measurable_id measurable_const measurable_const
  rw [laplace_mul β h3,laplace_freqWeight]

theorem laplace_advance [IsSFiniteKernel ρ] (hh : Measurable h) (hf : Measurable F) (β : ℝ) :
    laplace dt β (fun t => ∫⁻ u, F u ∂advance G h ρ t) =
    laplace dt β (fun s => ∫⁻ ζ, spectralStep G h β F ζ ∂ρ s) := by
  let B (s r : ℝ) := ∫⁻ ζ, ∫⁻ ξ, freqWeight (G r) h ζ ξ * F (ξ+ζ) ∂volume ∂ρ s
  have hm : Measurable (fun z : ((ℝ × ℝ) × Space d) × Space d =>
      freqWeight (G z.1.1.2) h z.1.2 z.2 * F (z.2+z.1.2)) :=
    (freqWeight_meas hh measurable_fst.fst.snd measurable_fst.snd measurable_snd).mul
      (hf.comp (measurable_snd.add measurable_fst.snd))
  have hB : Measurable (Function.uncurry B) :=
    hm.lintegral_prod_right'.lintegral_kernel_prod_right' (κ := ρ.comap Prod.fst measurable_fst)
  simp_rw [advance_test hh hf]
  rw [time_triangle hB]
  exact congrArg (laplace dt β) (funext fun _ => laplace_layer hh hf β)

theorem laplace_freqChain (hh : Measurable h) (hf : Measurable F) (hβ : 0 < β) (n : ℕ) :
    laplace dt β (fun t => ∫⁻ u, F u ∂freqChain G h n t) =
    (ENNReal.ofReal β)⁻¹ * ((spectralStep G h β)^[n] F) 0 := by
  induction n generalizing F with
  | zero =>
    simp only [freqChain,Kernel.const_apply,lintegral_dirac,Function.iterate_zero,Function.id_def]
    rw [laplace,lintegral_mul_const _ (expo_meas _),laplace_one hβ]
  | succ n ih =>
    simp only [freqChain]
    rw [laplace_advance hh hf,ih (spectralStep_meas hh hf),Function.iterate_succ_apply]

theorem laplace_Jterm (hh : Measurable h) (hβ : 0 < β) (n : ℕ) :
    laplace dt β (Jterm G h n) = (ENNReal.ofReal β)⁻¹ * Qterm G h β n := by
  simpa only [lintegral_one] using! laplace_freqChain (G := G) hh
    (measurable_const (a := (1:ℝ≥0∞))) hβ n

def momentSeries (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (C c : ℝ≥0∞) (t : ℝ) :=
  C * ∑' n : ℕ, c^n * Jterm G h n t

theorem momentSeries_meas (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (C c : ℝ≥0∞) :
    Measurable (momentSeries G h C c) :=
  measurable_const.mul (Measurable.tsum fun n => measurable_const.mul (Jterm_meas G h n))

theorem laplace_series (hh : Measurable h) (hβ : 0 < β) (C c : ℝ≥0∞) :
    laplace dt β (momentSeries G h C c) =
    C * (ENNReal.ofReal β)⁻¹ * ∑' n : ℕ, c^n * Qterm G h β n := by
  have hm (j : ℕ) : Measurable (fun t => c^j * Jterm G h j t) :=
    measurable_const.mul (Jterm_meas _ _ _)
  have h' : Measurable (fun t => ∑' j : ℕ, c^j * Jterm G h j t) := Measurable.tsum hm
  unfold momentSeries
  rw [laplace_const_mul β h',laplace_sum β hm,mul_assoc C,← ENNReal.tsum_mul_left (a := (ENNReal.ofReal β)⁻¹)]
  refine congrArg (C * ·) (tsum_congr fun n => ?_)
  rw [laplace_const_mul β (Jterm_meas _ _ _),laplace_Jterm hh hβ,mul_left_comm]

end BJ2026
