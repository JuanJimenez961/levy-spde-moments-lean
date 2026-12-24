module

public import BJ2026.CompoundMeasure

/-!
# The compound Poisson characteristic function and the law on finite windows
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {μ ν : Measure ℝ} {g : ℝ → ℝ≥0∞} {p c : ℝ} {r : ℝ≥0∞}

open Complex
variable [IsFiniteMeasure μ]

theorem charFun_integral_phase (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ x, LevyIntegration.phase t x ∂μ := by
  rw [charFun_apply_real]
  simp only [LevyIntegration.phase,ofReal_mul,mul_comm (t:ℂ)]

theorem finite_phase_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (LevyIntegration.phase t) μ :=
  (integrable_const (1:ℝ)).mono' (LevyIntegration.phase_continuous t).aestronglyMeasurable
    (ae_of_all _ (fun _ => (norm_phase _ _).le))

theorem jumpPower_charFun (n : ℕ) (t : ℝ) :
    charFun (jumpPower μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [jumpPower,charFun_dirac]
  | succ n ih => rw [jumpPower,charFun_conv,ih,pow_succ]

theorem jumpSeries_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (jumpSeries μ) t = exp (charFun μ t) := by
  have hi := finite_phase_integrable (jumpSeries μ) t
  rw [charFun_integral_phase,jumpSeries,integral_sum_measure hi,exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure,← charFun_integral_phase,jumpPower_charFun,poissonCoeff,
    ENNReal.toReal_ofReal (by positivity),real_smul]
  push_cast
  ring

theorem compound_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (compoundLaw μ) t = exp (∫ x, LevyIntegration.phase t x - 1 ∂μ) := by
  rw [charFun_integral_phase,compoundLaw,integral_smul_measure,← charFun_integral_phase,
    jumpSeries_charFun,real_smul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ofReal_exp,← exp_add,integral_sub (finite_phase_integrable μ _) (integrable_const _),
    integral_const,real_smul,mul_one,charFun_integral_phase]
  rw [ofReal_neg,neg_add_eq_sub]

variable {A : Type*} [MeasurableSpace A] {m : Measure A} {F : A → ℝ}

theorem compound_map_charFun (hm : Measurable F) [IsFiniteMeasure m] (t : ℝ) :
    charFun (compoundLaw (m.map F)) t = exp (∫ z, LevyIntegration.phase t (F z) - 1 ∂m) := by
  rw [compound_charFun,integral_map (f := fun x => LevyIntegration.phase t x - 1) hm.aemeasurable
    ((LevyIntegration.phase_continuous t).sub continuous_const).aestronglyMeasurable]

theorem rawOn_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : Noise d P) {D : Set (Marks d)} {f : Marks d → ℝ}
    (hD : MeasurableSet D) (hd : ξ.intensity D ≠ ∞) (hf : Measurable f)
    (hi : ∀ᵐ ω ∂P, IntegrableOn f D (ξ.N ω)) (hm : AEMeasurable (rawOn ξ D f) P) :
    P.map (rawOn ξ D f) = compoundLaw ((ξ.intensity.restrict D).map f) := by
  let _ := ξ.isProbability
  let _ : IsFiniteMeasure (ξ.intensity.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hd⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_phase hm,rawOn_phase ξ hD hd hf hi,compound_map_charFun hf]

end BJ2026
