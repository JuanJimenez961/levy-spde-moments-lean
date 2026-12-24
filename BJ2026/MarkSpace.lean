module

public import BJ2026.Marked

/-!
# The marked Itô integral as an L² map

We derive mixed inner products directly from the extension inequality
in LevyIntegration. The comparison field needs a finite first moment.
The other integrand needs only a finite second moment.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

theorem moment_two_iff (hf : AEMeasurable f μ) :
    moment μ 2 f ≠ ∞ ↔ MemLp f 2 μ := by
  simpa using moment_finite_iff (by norm_num : (0:ℝ) < 2) hf

theorem inner_toLp (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  simp [hx,hy,mul_comm]

theorem norm_toLp_sq (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = (moment μ 2 f).toReal := by
  rw [← real_inner_self_eq_norm_sq,inner_toLp]
  simp_rw [← sq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hf.aestronglyMeasurable.pow 2)]
  simp_rw [square_to_enorm]
  rfl

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {R S : MarkField d Ω} {I : Ω → ℝ}

structure MarkSpace (ξ : Noise d P) (R : MarkField d Ω) : Prop where
  pred : ξ.RealPredictable R
  sq : MemLp (Function.uncurry R) 2 (P.prod ξ.intensity)

structure MarkTest (ξ : Noise d P) (R : MarkField d Ω) : Prop extends MarkSpace ξ R where
  first : Integrable (Function.uncurry R) (P.prod ξ.intensity)

def MarkSpace.vec (h : MarkSpace ξ R) := h.sq.toLp _

theorem MarkSpace.power (h : MarkSpace ξ R) :
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  have e := (moment_two_iff h.pred.measurable.aemeasurable).mpr h.sq
  rw [moment,lintegral_prod _ (h.pred.measurable.eNorm.pow_const _).aemeasurable] at e
  exact e

theorem MarkTest.finite (h : MarkTest ξ R) :
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  have e := (hasFiniteIntegral_def _ _).mp h.first.hasFiniteIntegral
  rw [lintegral_prod _ h.pred.measurable.eNorm.aemeasurable] at e
  exact e.ne

theorem MarkTest.compensated (h : MarkTest ξ R) : ξ.CompensatedL2 R (ξ.centered R) :=
  ⟨ξ.centered_aemeasurable h.pred h.finite,
   ne_top_of_le_ne_top h.power (ξ.isometry h.pred h.finite),
   fun hp hf => centered_difference_le hp h.pred hf h.finite⟩

theorem MarkSpace.norm (h : MarkSpace ξ R) (hi : ξ.CompensatedL2 R I) :
    ‖hi.memLp_two.toLp I‖^2 = ‖h.vec‖^2 := by
  rw [vec,norm_toLp_sq,norm_toLp_sq,moment,moment,
    lintegral_prod _ (h.pred.measurable.eNorm.pow_const _).aemeasurable]
  exact congrArg ENNReal.toReal (hi.energy_eq h.pred h.power)

theorem MarkSpace.compare (h : MarkSpace ξ R) (hi : ξ.CompensatedL2 R I)
    (g : MarkTest ξ S) :
    ⟪g.vec,h.vec⟫ ≤ ⟪g.compensated.memLp_two.toLp _,hi.memLp_two.toLp I⟫ := by
  have hs := g.compensated
  have e : ‖hs.memLp_two.toLp _ - hi.memLp_two.toLp _‖^2 ≤ ‖g.vec - h.vec‖^2 := by
    rw [vec,vec,← MemLp.toLp_sub,← MemLp.toLp_sub,norm_toLp_sq,norm_toLp_sq]
    have hf := g.sq.sub h.sq
    refine ENNReal.toReal_mono ((moment_two_iff hf.aestronglyMeasurable.aemeasurable).mpr hf) ?_
    rw [moment,moment,lintegral_prod _ ((g.pred.measurable.sub h.pred.measurable).eNorm.pow_const
      (2:ℝ)).aemeasurable]
    exact hi.2.2 g.pred g.finite
  rw [norm_sub_sq_real,norm_sub_sq_real,g.norm hs,h.norm hi] at e
  linarith

theorem MarkTest.neg (h : MarkTest ξ R) : MarkTest ξ (-R) :=
  ⟨⟨h.pred.realtest measurable_neg,h.sq.neg⟩,h.first.neg⟩

theorem MarkSpace.inner (h : MarkSpace ξ R) (hi : ξ.CompensatedL2 R I)
    (g : MarkTest ξ S) :
    ⟪g.compensated.memLp_two.toLp _,hi.memLp_two.toLp I⟫ = ⟪g.vec,h.vec⟫ := by
  refine le_antisymm ?_ (h.compare hi g)
  have hn := h.compare hi g.neg
  have e : ξ.centered (-S) = -ξ.centered S := by
    funext ω
    simp only [centered,Pi.neg_apply,integral_neg]
    ring
  have e₁ : g.neg.compensated.memLp_two.toLp _ = -g.compensated.memLp_two.toLp _ := by
    rw [← MemLp.toLp_neg]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq e)
  have e₂ : g.neg.vec = -g.vec := MemLp.toLp_neg g.sq
  rw [e₁,e₂,inner_neg_left,inner_neg_left,neg_le_neg_iff] at hn
  exact hn

end BJ2026
