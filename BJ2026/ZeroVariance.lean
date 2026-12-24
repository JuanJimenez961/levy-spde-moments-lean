module

public import BJ2026.WhiteIntegral
public import BJ2026.WhiteAdditivity

/-!
# The zero variance convention for the Lévy basis and its integral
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

variable {I : Ω → ℝ} {R : Set (ST d)}

theorem variance_zero_iff (ξ : Noise d P) : ξ.variance = 0 ↔ ξ.ν = 0 :=
  markMoment_eq_zero_iff ξ.noZero zero_lt_two

theorem variance_positive_iff (ξ : Noise d P) : 0 < ξ.variance ↔ ξ.ν ≠ 0 :=
  pos_iff_ne_zero.trans (not_congr (variance_zero_iff ξ))

theorem BasisIncrement.zero_variance (hx : BasisIncrement ξ R I) (hw : ξ.White)
    (hv : ξ.variance = 0) : I =ᵐ[P] 0 :=
  det_integral_zero hw hx.test.meas hx.test.mem hx.test.eval (.inr ((variance_zero_iff ξ).mp hv))

theorem integral_zero_variance (hw : ξ.White) (hv : ξ.variance = 0)
    (hh : ξ.Predictable H) (he : fieldEnergy H P ≠ ∞) (hi : ξ.IsIntegral H I) :
    I =ᵐ[P] 0 := by
  rw [← moment_eq_zero_iff zero_lt_two (hw.memLp hh he hi).aemeasurable]
  change (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) = 0
  rw [hw.energy_eq hh he hi,hv,zero_mul]

theorem process_zero_variance (hw : ξ.White) (hv : ξ.variance = 0)
    (hh : ξ.Predictable H) (he : LocallySquareIntegrable H P) (hi : ξ.IsIntegralProcess H X)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω) : ∀ᵐ ω ∂P, ∀ t, X t ω = 0 := by
  have h₀ : ξ.IsIntegralProcess H (fun _ _ => 0) := fun t =>
    ⟨(hi t).1,(hi t).2.congr_right (integral_zero_variance hw hv (hh.upTo t) (he t) (hi t))⟩
  exact hi.indistinguishable h₀ (hc.mono fun _ h => h.1)
    (ae_of_all _ fun _ => IsRightContinuous.const)

end BJ2026
