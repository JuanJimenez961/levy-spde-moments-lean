module

public import BJ2026.TimeProjection
public import LevyIntegration.Variance.Process

/-!
# The weighted integral on the completion and its càdlàg martingale
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

namespace CellDomain
variable (b : CellDomain ξ κ Z)

def integralAt (hw : ξ.White) (hz : ξ.Predictable Z) (t : ℝ≥0) :
    b.completion →L[ℝ] Lp ℝ 2 P :=
  (b.integral hw hz).comp (b.toTime t)

/-- On the full domain, the integrand on the right-hand side is the
continuous extension of multiplication. -/
theorem integralAt_eq (hw : ξ.White) (hz : ξ.Predictable Z) (v : b.completion) (t : ℝ≥0) :
    b.integralAt hw hz t v = hw.coloredL2 κ (b.multiply hz (b.toTime t v)) := rfl

theorem integralAt_isometry (hw : ξ.White) (hz : ξ.Predictable Z) (v : b.completion) (t : ℝ≥0) :
    (∫ ω, (b.integralAt hw hz t v ω)^2 ∂P) = ξ.variance.toReal * ‖b.toTime t v‖^2 :=
  b.isometry hw hz _

theorem integralAt_rep (hw : ξ.White) (hz : ξ.Predictable Z) (v : b.completion)
    (hp : ξ.Predictable J) (he : J =ᵐ[(base d).prod P] v.val) (t : ℝ≥0) :
    ξ.IsIntegral (upTo t J) (b.integralAt hw hz t v) := by
  rw [b.integralAt_eq hw hz v t]
  exact coloredL2_rep hw _ (hp.upTo t)
    ((upTo_congr he t).trans (timeProjection_ae v.val t).symm)

/-- Every element admits a single process version, including elements
constructed only by closure. -/
theorem integral_process (hw : ξ.White) (hz : ξ.Predictable Z) (v : b.completion) :
    ∃ X, Martingale X ξ.F P ∧ (∀ ω, IsCadlag fun t => X t ω) ∧
      (∀ t, MemLp (X t) 2 P) ∧ ∀ t, X t =ᵐ[P] b.integralAt hw hz t v := by
  let _ := ξ.isProbability
  obtain ⟨J,hp,he⟩ := colorSpace_predictable ξ κ (b.color_le hz v.property)
  have hi : fieldEnergy J P ≠ ∞ :=
    (fieldEnergy_ne_top_iff hp.measurable).mpr ((Lp.memLp v.val).ae_eq he.symm)
  obtain ⟨X,hX,hM,hL,hC,_⟩ := hw.cadlag_martingale hp (local_of_energy hi)
  exact ⟨X,hM,hC,hL,fun t => tendstoInMeasure_ae_unique (hX t).2
    (b.integralAt_rep hw hz v hp he t).2⟩

theorem time_ofPlus (hh : ξ.Predictable H) (a : Plus P (spaceVolume d) κ (H*Z)) (t : ℝ≥0) :
    b.toTime t (b.ofPlus hh a) = b.ofPlus (hh.upTo t) (a.restrict_weight t) := by
  apply Subtype.ext
  change timeProjection d P t a.vec = (a.restrict_weight t).vec
  rw [a.time_vec]
  apply Lp.ext
  refine (a.time t).memLp.coeFn_toLp.trans (EventuallyEq.trans ?_
    (a.restrict_weight t).memLp.coeFn_toLp.symm)
  rw [upTo_weight]

theorem integralAt_ofPlus (hw : ξ.White) (hz : ξ.Predictable Z) (hh : ξ.Predictable H)
    (a : Plus P (spaceVolume d) κ (H*Z)) (t : ℝ≥0) :
    ξ.ColoredIntegral κ (upTo t (H*Z)) (b.integralAt hw hz t (b.ofPlus hh a)) := by
  rw [integralAt,ContinuousLinearMap.comp_apply,b.time_ofPlus hh a t,← upTo_weight]
  exact b.integral_ofPlus hw hz _ _

theorem weighted_transfer (hw : ξ.White) (hz : ξ.Predictable Z) (hh : ξ.Predictable H)
    (a : Plus P (spaceVolume d) κ (H*Z)) :
    ∃ X, ξ.ColoredProcess κ (H*Z) X ∧ Martingale X ξ.F P ∧
      (∀ ω, IsCadlag fun t => X t ω) ∧
      (∀ t, X t =ᵐ[P] b.integralAt hw hz t (b.ofPlus hh a)) ∧
      ∀ t, (∫ ω, (X t ω)^2 ∂P) = ξ.variance.toReal * ‖(a.time t).vec‖^2 := by
  have hd := a.colorDomain (predictable_product hh hz)
  have hl : ξ.LocalColorDomain κ (H*Z) :=
    ⟨hd.kernel,hd.predictable,hd.convolution,local_of_energy hd.energy⟩
  obtain ⟨X,hX,hM,_,hC,_⟩ := hw.colored_cadlag hl
  have he (t) := (hX.at_time t).unique (b.integralAt_ofPlus hw hz hh a t)
  refine ⟨X,hX,hM,hC,he,fun t => ?_⟩
  refine (integral_congr_ae ((he t).pow_const 2)).trans ((b.integralAt_isometry hw hz _ _).trans ?_)
  change _ * ‖timeProjection d P t a.vec‖^2 = _
  rw [a.time_vec]

end CellDomain

end BJ2026
