module

public import BJ2026.BigMarks

/-!
# Moment criterion for arbitrary drift, including orders below one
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

/-- Split a basis value at the unit threshold with the drift convention
of Section 2. The random variables are identified up to null sets. -/
theorem BasisIncrement.decompose (hx : BasisIncrement ξ D X) :
    ∃ Z, ξ.CompensatedL2 (fun _ => smallCell D) Z ∧
      X =ᵐ[P] (fun _ => ξ.b * (base d).real D) + bigCell ξ D + Z := by
  let H := (Prod.fst ⁻¹' D : Set (ST d × Ω)).indicator (fun _ => (1:ℝ))
  obtain ⟨Z,hZ,e⟩ := hx.value
  have hs : (fun (ω : Ω) (a : Marks d) => H (a.1,ω) *
      (if |a.2| ≤ 1 then a.2 else 0)) = (fun _ => smallCell D) := by
    funext ω a
    by_cases h : a.1 ∈ D <;> simp [H,h,smallCell,χ,cellMark,marked]
  refine ⟨Z,hs ▸ hZ,?_⟩
  filter_upwards [e] with ω he
  have hh : (fun y => H (y,ω)) = D.indicator 1 := by
    funext y
    by_cases h : y ∈ D <;> simp [H,h]
  have hl : (fun a : Marks d => H (a.1,ω) * (if 1 < |a.2| then a.2 else 0)) =
      (bigRegion D).indicator Prod.snd := by
    funext a
    by_cases h : a.1 ∈ D <;> simp [H,h,bigRegion,indicator]
  change X ω = ξ.b * (∫ y, H (y,ω) ∂base d) +
    (∫ a, H (a.1,ω) * (if 1 < |a.2| then a.2 else 0) ∂ξ.N ω) + Z ω at he
  rw [hh,hl,integral_indicator_one hx.meas,integral_indicator (bigRegion_meas hx.meas)] at he
  exact he

theorem BasisIncrement.moment_iff (hx : BasisIncrement ξ D X) (hp : 0 < p) :
    moment P p X ≠ ∞ ↔ base d D = 0 ∨
      markMoment (ξ.ν.restrict {z : ℝ | 1 < |z|}) p ≠ ∞ := by
  let _ := ξ.isProbability
  obtain ⟨Z,hZ,e⟩ := hx.decompose
  have hz := (moment_finite_iff hp hZ.1).mp
    (moment_of_two_tilts hp hZ.1 (hx.small_tilt hZ))
  have hc := memLp_const (μ := P) (p := ENNReal.ofReal p) (ξ.b * (base d).real D)
  rw [← hx.large_moment hp,moment_finite_iff hp hx.aemeasurable,
    moment_finite_iff hp hx.large_meas,memLp_congr_ae e]
  refine ⟨fun h => ?_,fun h => (hc.add h).add hz⟩
  simpa only [add_sub_cancel_right,add_sub_cancel_left] using (h.sub hz).sub hc

theorem BasisIncrement.moment_positive_volume (hx : BasisIncrement ξ D X) (hd : base d D ≠ 0)
    (hp : 0 < p) : moment P p X ≠ ∞ ↔
      markMoment (ξ.ν.restrict {z : ℝ | 1 < |z|}) p ≠ ∞ := by
  rw [hx.moment_iff hp,or_iff_right hd]

end BJ2026
