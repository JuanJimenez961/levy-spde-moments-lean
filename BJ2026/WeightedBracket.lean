module

public import BJ2026.WeightedSections

/-!
# Predictable covariation of the weighted martingale measure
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

variable {W : ColoredFamily d Ω}

def weightedBracket (ξ : Noise d P) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (D E : NoiseSet d) :=
  crossBracket ξ (color κ (D.weight Z)) (color κ (E.weight Z))

theorem weightedBracket_eq (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z)
    (a : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    ∀ᵐ ω ∂P, ∀ t, weightedBracket ξ κ Z D E t ω =
      ξ.variance.toReal * ∫ r in Ioc 0 (t:ℝ), sectionCovariance D E f Z r ω := by
  have hd := D.weight_domain b hz
  have he := E.weight_domain b hz
  filter_upwards [weighted_covariance_ae b hz a hn D E,
    crossBracket_integral hd.transformed he.transformed hd.finite he.finite] with ω hω hi
  intro t
  rw [weightedBracket,hi]
  exact congrArg (ξ.variance.toReal * ·) (integral_congr_ae
    (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hω))

theorem IsWeighted.covariation (hW : IsWeighted ξ κ Z W) (b : CellDomain ξ κ Z)
    (hz : ξ.Predictable Z) (a : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    IsStronglyPredictable ξ.F (weightedBracket ξ κ Z D E) ∧
    Martingale (fun t ω => W D t ω * W E t ω - weightedBracket ξ κ Z D E t ω) ξ.F P ∧
    ∀ᵐ ω ∂P, weightedBracket ξ κ Z D E 0 ω = 0 ∧
      Continuous (fun t => weightedBracket ξ κ Z D E t ω) ∧
      LocallyBoundedVariationOn (fun t => weightedBracket ξ κ Z D E t ω) univ ∧
      ∀ t, weightedBracket ξ κ Z D E t ω =
        ξ.variance.toReal * ∫ r in Ioc 0 (t:ℝ), ∫ y in D.region, ∫ z in E.region,
          Z ((r,y),ω) * Z ((r,z),ω) * f (y-z) := by
  have hp := (hW D).domain.transformed
  have hq := (hW E).domain.transformed
  have hi := (hW D).domain.finite
  have hj := (hW E).domain.finite
  refine ⟨crossBracket_predictable hp hq,crossBracket_martingale (hW D).white hp hq hi hj
    (hW D).integral (hW E).integral,?_⟩
  filter_upwards [crossBracket_paths hp hq hi hj,weightedBracket_eq b hz a hn D E] with ω hw he
  exact ⟨hw.1,hw.2.1,hw.2.2,he⟩

/-- The uniform second moment bound suffices for constructing the measure.
No stationarity assumption is used for its covariation. -/
theorem weighted_measure (hw : ξ.White) (hz : ξ.Predictable Z) (a : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (hc : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C)) :
    CellDomain ξ κ Z ∧ ∃ W, IsWeighted ξ κ Z W ∧
      (∀ D, Martingale (W D) ξ.F P ∧ (∀ t, MemLp (W D t) 2 P) ∧
        ∀ ω, IsCadlag fun t => W D t ω) ∧
      ∀ D E, IsStronglyPredictable ξ.F (weightedBracket ξ κ Z D E) ∧
        Martingale (fun t ω => W D t ω * W E t ω - weightedBracket ξ κ Z D E t ω) ξ.F P ∧
        ∀ᵐ ω ∂P, ∀ t, weightedBracket ξ κ Z D E t ω =
          ξ.variance.toReal * ∫ r in Ioc 0 (t:ℝ), sectionCovariance D E f Z r ω := by
  have b := cellDomain_of_envelope ξ a.a.kernel.1 (spectral_local a.a a.b hn) hz.measurable hc he
  obtain ⟨W,hW,hm⟩ := weighted_exists hw b hz
  refine ⟨b,W,hW,hm,fun D E => ?_⟩
  have hcov := hW.covariation b hz a hn D E
  exact ⟨hcov.1,hcov.2.1,weightedBracket_eq b hz a hn D E⟩

end BJ2026
