module

public import BJ2026.CompensatedPhase
public import BJ2026.WhiteAdditivity

/-!
# Lévy–Khintchine formulas without a first-moment condition at zero
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {D E : Set (ST d)} {X Y : Ω → ℝ} {ι : Type*} {B : ι → Set (ST d)} {Z : ι → Ω → ℝ}
open Complex
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {F : A → ℝ} {φ : ST d → ℝ}

theorem tail_integrable_of_square (hm : Measurable F) (hi : MemLp F 2 μ) :
    Integrable (fun x => F x - χ (F x)) μ := by
  refine hi.integrable_sq.mono' (hm.sub (measurable_χ.comp hm)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [χ]
  split
  · simpa using sq_nonneg (F x)
  next h =>
    rw [sub_zero,Real.norm_eq_abs,← sq_abs]
    exact le_self_pow₀ (le_of_not_ge h) (by norm_num)

theorem compensatedTerm_integrable (hm : Measurable F) (hi : MemLp F 2 μ) (u : ℝ) :
    Integrable (fun x => compensatedTerm u (F x)) μ := by
  have hc : Continuous (compensatedTerm u) := by
    unfold compensatedTerm LevyIntegration.phase
    fun_prop
  refine ((hi.mul_const u).integrable_sq.div_const 2).mono'
    (hc.measurable.comp hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact compensatedTerm_bound u _

theorem integral_compensatedTerm (hm : Measurable F) (hi : MemLp F 2 μ) (u : ℝ) :
    (∫ x, compensatedTerm u (F x) ∂μ) = ↑((-(∫ x, F x - χ (F x) ∂μ))*u) * I +
      ∫ x, jumpTerm u (F x) ∂μ := by
  have hT := tail_integrable_of_square hm hi
  let R (x) := (↑((F x - χ (F x))*u) : ℂ) * I
  have he : (∫ x, R x ∂μ) = (↑((∫ x, F x - χ (F x) ∂μ)*u) : ℂ) * I := by
    rw [← integral_mul_const,← integral_complex_ofReal,← integral_mul_const]
  have hr : Integrable R μ := (hT.mul_const u).ofReal.mul_const I
  have e (x) : jumpTerm u (F x) = compensatedTerm u (F x) + R x := by
    unfold jumpTerm compensatedTerm R
    push_cast
    ring
  simp_rw [e]
  rw [integral_add (compensatedTerm_integrable hm hi u) hr,he]
  push_cast
  ring

theorem white_mark_square (hw : ξ.White) : MemLp id 2 ξ.ν :=
  (moment_two_iff measurable_id.aemeasurable).mp hw.finite

theorem white_exponent (hw : ξ.White) (u : ℝ) :
    ξ.exponent u = ∫ z, compensatedTerm u z ∂ξ.ν := by
  rw [Noise.exponent,hw.drift_base]
  exact (integral_compensatedTerm measurable_id (white_mark_square hw) u).symm

theorem BasisIncrement.charFun (hx : BasisIncrement ξ D X) (hw : ξ.White) (u : ℝ) :
    MeasureTheory.charFun (P.map X) u =
      exp ((base d).real D * ∫ z, compensatedTerm u z ∂ξ.ν) := by
  rw [hx.value.charFun hx.meas hx.finite,white_exponent hw,real_smul]

theorem WhiteTest.marked_square (hx : WhiteTest ξ φ X) (hw : ξ.White) :
    MemLp (marked φ) 2 ξ.intensity := by
  rw [← moment_two_iff (measurable_marked hx.meas).aemeasurable,
    ← det_isometry hw hx.meas hx.mem hx.eval]
  exact (moment_two_iff (hx.square hw).aemeasurable).mpr (hx.square hw)

theorem WhiteTest.compensator (hx : WhiteTest ξ φ X) (hw : ξ.White) :
    (∫ x, ξ.drift (φ x) ∂base d) =
      -(∫ z, marked φ z - χ (marked φ z) ∂ξ.intensity) := by
  let _ := ξ.sigmaFinite
  have hi := tail_integrable_of_square (measurable_marked hx.meas) (hx.marked_square hw)
  rw [intensity,integral_prod _ hi]
  simp only [hw.drift_eq,integral_neg,marked]

theorem WhiteTest.charFun (hx : WhiteTest ξ φ X) (hw : ξ.White) (u : ℝ) :
    MeasureTheory.charFun (P.map X) u =
      exp (∫ z, compensatedTerm u (marked φ z) ∂ξ.intensity) := by
  rw [charFun_phase (hx.square hw).aemeasurable,hx.eval.phase_deterministic hx.meas,
    hx.compensator hw,integral_compensatedTerm (measurable_marked hx.meas) (hx.marked_square hw)]
  rfl

end BJ2026
