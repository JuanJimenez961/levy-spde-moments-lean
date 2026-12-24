module

public import BJ2026.Phase

/-!
# Fourier integrals of measures with finite polynomial moments

The weighted hypothesis holds for Schwartz functions, compactly supported
finite measures and the measures in Theorem 3.2.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


structure Rapid (μ : Measure (Space d)) (F : Space d → ℂ) : Prop where
  meas : Measurable F
  weight (n : ℕ) : Integrable (fun y => wt n y * ‖F y‖) μ

def massFT (μ : Measure (Space d)) (F : Space d → ℂ) (ξ : Space d) :=
  ∫ y, phase y ξ * F y ∂μ

def cConv (μ : Measure (Space d)) (F k : Space d → ℂ) (w : Space d) :=
  ∫ y, F y * k (w-y) ∂μ

theorem massFT_volume (F : Space d → ℂ) : massFT volume F = 𝓕 F := by
  ext1 ξ
  simp only [massFT,phase,Real.fourier_eq,Circle.smul_def,smul_eq_mul]

theorem rapid_schwartz (φ : 𝓢(Space d,ℂ)) : Rapid volume φ := by
  refine ⟨φ.continuous.measurable,fun n => ?_⟩
  have e : ∀ x : Space d, wt n x ≤ 2^n * (1+‖x‖^n) := by
    intro x
    rcases le_total ‖x‖ 1 with b|b
    · exact (pow_le_pow_left₀ (by positivity) (show 1 + ‖x‖ ≤ 2 by linarith) n).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
    refine (pow_le_pow_left₀ (by positivity) (show 1 + ‖x‖ ≤ 2*‖x‖ by linarith) n).trans ?_
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  have hi := (φ.integrable.norm.add (φ.integrable_pow_mul volume n)).const_mul
    ((2:ℝ)^n)
  apply hi.mono' ((wt_continuous n).measurable.mul φ.continuous.measurable.norm).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (norm_nonneg _))]
  convert mul_le_mul_of_nonneg_right (e x) (norm_nonneg (φ x)) using 1
  ring

variable {μ : Measure (Space d)} {F k : Space d → ℂ}

theorem Rapid.integrable (hF : Rapid μ F) : Integrable F μ := by
  exact (hF.weight 0).mono' hF.meas.aestronglyMeasurable (ae_of_all _ fun x => by simp [wt])

theorem massFT_norm_le (μ : Measure (Space d)) (F : Space d → ℂ) (ξ : Space d) :
    ‖massFT μ F ξ‖ ≤ ∫ y, ‖F y‖ ∂μ := by
  simpa only [massFT,norm_mul,phase_norm,one_mul] using
    norm_integral_le_integral_norm (μ := μ) (fun y => phase y ξ * F y)

variable [SFinite μ]

theorem cConv_meas (hF : Measurable F) (hk : Measurable k) : Measurable (cConv μ F k) :=
  (((hF.comp measurable_snd).mul (hk.comp
    (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

theorem massFT_meas (hF : Measurable F) : Measurable (massFT μ F) :=
  ((phase_continuous.measurable.mul
    (hF.comp measurable_fst)).stronglyMeasurable.integral_prod_left').measurable

theorem integrable_roll {a b : Space d → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ia : Integrable a) (ib : Integrable b μ) :
    Integrable (fun p : Space d × Space d => a (p.1-p.2) * b p.2) (volume.prod μ) := by
  have hm : Measurable (fun p : Space d × Space d => a (p.1-p.2) * b p.2) :=
    (ha.comp (measurable_fst.sub measurable_snd)).mul
    (hb.comp measurable_snd)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y => (ia.comp_sub_right y).mul_const (b y),?_⟩
  have he (y) : (∫ x, ‖a (x-y) * b y‖) = (∫ x, ‖a x‖) * ‖b y‖ := by
    simp only [norm_mul,integral_mul_const]
    rw [integral_sub_right_eq_self (fun x => ‖a x‖)]
  simp only [he]
  exact ib.norm.const_mul _

end BJ2026
