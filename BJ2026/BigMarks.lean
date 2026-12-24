module

public import BJ2026.SmallMarks

/-!
# Large-jump moments on a space-time cell
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {D E : Set (ST d)} {X Y : Ω → ℝ} {ι : Type*} {B : ι → Set (ST d)} {Z : ι → Ω → ℝ}

variable {p : ℝ}

def bigCell (ξ : Noise d P) (D : Set (ST d)) : Ω → ℝ :=
  rawOn ξ (bigRegion D) Prod.snd

theorem BasisIncrement.large_integrable (hx : BasisIncrement ξ D X) :
    ∀ᵐ ω ∂P, IntegrableOn Prod.snd (bigRegion D) (ξ.N ω) := by
  filter_upwards [(ξ.deterministic_predictable hx.test.meas).finite hx.test.eval.1] with ω hω
  rw [← integrable_indicator_iff (bigRegion_meas hx.meas),← funext (cellMark_above D)]
  exact (hω.2 0).1

theorem BasisIncrement.large_meas (hx : BasisIncrement ξ D X) :
    AEMeasurable (bigCell ξ D) P := by
  have h := (ξ.deterministic_predictable hx.test.meas).jump.truncate 0
  have ha : ∀ᵐ ω ∂P, Integrable (fun a => above 0 (cellMark D a)) (ξ.N ω) := by
    filter_upwards [hx.large_integrable] with ω hω
    rwa [funext (cellMark_above D),integrable_indicator_iff (bigRegion_meas hx.meas)]
  refine (h.sample_meas ha).congr ?_
  filter_upwards with ω
  change (∫ a, above 0 (cellMark D a) ∂ξ.N ω) = _
  rw [funext (cellMark_above D),integral_indicator (bigRegion_meas hx.meas)]
  rfl

theorem bigRegion_moment (ξ : Noise d P) (D : Set (ST d)) (p : ℝ) :
    moment (ξ.intensity.restrict (bigRegion D)) p Prod.snd =
      base d D * markMoment (ξ.ν.restrict {z : ℝ | 1 < |z|}) p := by
  let _ := ξ.sigmaFinite
  rw [moment,bigRegion,intensity,← Measure.prod_restrict,
    lintegral_prod _ (measurable_snd.eNorm.pow_const p).aemeasurable]
  simp only [lintegral_const,Measure.restrict_apply_univ]
  exact mul_comm _ _

theorem BasisIncrement.large_moment (hx : BasisIncrement ξ D X) (hp : 0 < p) :
    moment P p (bigCell ξ D) ≠ ∞ ↔ base d D = 0 ∨
      markMoment (ξ.ν.restrict {z : ℝ | 1 < |z|}) p ≠ ∞ := by
  rw [bigCell,rawOn_moment_iff ξ hp (bigRegion_meas hx.meas) hx.large_finite
    measurable_snd hx.large_integrable hx.large_meas,bigRegion_moment]
  by_cases h : base d D = 0
  · simp [h]
  simp [h, ne_eq, ENNReal.mul_eq_top, hx.finite]

end BJ2026
