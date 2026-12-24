module

public import BJ2026.BasisDivision
public import BJ2026.CompoundLaplace

/-!
# Small and large jumps on a deterministic set of finite volume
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

def cellMark (D : Set (ST d)) : Marks d → ℝ :=
  marked (D.indicator 1)

def smallCell (D : Set (ST d)) : Marks d → ℝ := χ ∘ cellMark D

def bigRegion (D : Set (ST d)) := D ×ˢ {z : ℝ | 1 < |z|}

theorem bigRegion_meas (hm : MeasurableSet D) : MeasurableSet (bigRegion D) :=
  hm.prod (measurableSet_lt measurable_const continuous_abs.measurable)

theorem cellMark_active (D : Set (ST d)) :
    activeMarks (cellMark D) 0 = bigRegion D := by
  ext a
  by_cases h : a.1 ∈ D <;> simp [activeMarks,cellMark,marked,bigRegion,h]

theorem cellMark_above (D : Set (ST d)) (a : Marks d) :
    above 0 (cellMark D a) = (bigRegion D).indicator Prod.snd a := by
  by_cases h : a.1 ∈ D <;> simp [above,cellMark,marked,bigRegion,indicator,h]

theorem BasisIncrement.truncated (hx : BasisIncrement ξ D X) :
    (∫⁻ a, (min 1 ‖cellMark D a‖ₑ) ^ (2:ℝ) ∂ξ.intensity) ≠ ∞ := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  have hg : Measurable (cellMark D) := measurable_marked hx.test.meas
  obtain ⟨ω,hω⟩ := hx.test.eval.1.exists
  rw [intensity,lintegral_prod _ ((measurable_const.min hg.eNorm).pow_const _).aemeasurable]
  exact ne_top_of_le_ne_top hω (lintegral_mono fun _ => le_add_self)

theorem BasisIncrement.small_square (hx : BasisIncrement ξ D X) :
    MemLp (smallCell D) 2 ξ.intensity := by
  have hg : Measurable (smallCell D) := measurable_χ.comp (measurable_marked hx.test.meas)
  apply (moment_two_iff hg.aemeasurable).mp
  refine ne_top_of_le_ne_top hx.truncated (lintegral_mono fun a =>
    ENNReal.rpow_le_rpow (le_min ?_ ?_) (by norm_num))
  · rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_χ_le_one _)
  · change ‖χ (cellMark D a)‖ₑ ≤ _
    unfold χ
    split <;> simp

theorem BasisIncrement.large_finite (hx : BasisIncrement ξ D X) :
    ξ.intensity (bigRegion D) ≠ ∞ := by
  rw [← cellMark_active]
  exact activeMarks_finite (measurable_marked hx.test.meas) hx.truncated 0

theorem BasisIncrement.large_count (hx : BasisIncrement ξ D X) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ξ.N ω (bigRegion D) = (n : ℝ≥0∞) := by
  have h := ξ.ae_nat_count (positivePart_meas (bigRegion_meas hx.meas)) (fun _ h => h.2)
    (ne_top_of_le_ne_top hx.large_finite (measure_mono inter_subset_left))
  filter_upwards [h,positivePart_sample ξ (bigRegion D)] with ω hω hw
  rwa [← measure_congr hw]

theorem BasisIncrement.small_tilt (hx : BasisIncrement ξ D X)
    (hz : ξ.CompensatedL2 (fun _ => smallCell D) Y) (c : ℝ) :
    (∫⁻ ω, realTilt c (Y ω) ∂P) ≠ ∞ :=
  small_jump_exponential (measurable_χ.comp (measurable_marked hx.test.meas))
    (fun _ => abs_χ_le_one _) hx.small_square
    ((ξ.deterministic_predictable hx.test.meas).jump.realtest measurable_χ) hz c

end BJ2026
