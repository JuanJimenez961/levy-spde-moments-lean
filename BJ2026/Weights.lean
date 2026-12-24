module

public import BJ2026.Equation

/-!
# Local weighted bounds for Picard iteration
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


/-- The time clamp is relevant only on the constant extension to t < 0. -/
def WeightedOn (P : Measure Ω) (p β T : ℝ) (Z : LevyIntegration.Field d Ω) (C : ℝ≥0∞) :=
  ∀ a : ST d, a.1 ≤ T → pnorm P p (pt Z a) ≤ C * expo β (max a.1 0)

theorem WeightedOn.window (h : WeightedOn P p β T Z C) (ha : a.1 ≤ T)
    (u : ST d) (hu : u.1 ∈ Ioo 0 a.1) : pnorm P p (pt Z u) ≤ C * expo β u.1 := by
  simpa only [max_eq_left hu.1.le] using h u (hu.2.le.trans ha)

theorem WeightedOn.mono (h : WeightedOn P p β T Z C) (hcd : C ≤ D) : WeightedOn P p β T Z D :=
  fun a ha => (h a ha).trans (mul_le_mul_left hcd _)

theorem WeightedOn.unweight (h : WeightedOn P p β T Z C) (hβ : 0 ≤ β) (ha : a.1 ≤ T) :
    pnorm P p (pt Z a) ≤ C * expo β (max T 0) :=
  (h a ha).trans (mul_le_mul_right (expo_mono hβ (max_le_max ha le_rfl)) _)

theorem WeightedOn.of_const (hβ : 0 ≤ β)
    (h : ∀ a : ST d, a.1 ≤ T → pnorm P p (pt Z a) ≤ C) : WeightedOn P p β T Z C :=
  fun a ha => (h a ha).trans (le_mul_of_one_le_right zero_le (one_le_expo hβ (le_max_right _ _)))

theorem WeightedOn.sub (h : WeightedOn P p β T Z C) (g : WeightedOn P p β T Y D)
    (hp : 1 ≤ p) : WeightedOn P p β T (Z-Y) (C+D) := by
  intro a ha
  rw [add_mul]
  exact (pnorm_sub hp (pt Z a) (pt Y a)).trans (add_le_add (h a ha) (g a ha))

theorem WeightedOn.comp [IsProbabilityMeasure P] (h : WeightedOn P p β T Z C)
    (hp : 1 ≤ p) (hβ : 0 ≤ β) (hz : Measurable Z) (hf : LipschitzWith L f) :
    WeightedOn P p β T (f ∘ Z) (‖f 0‖ₑ + L*C) := by
  intro a ha
  rw [add_mul,mul_assoc]
  exact (pnorm_growth hf (pt_meas hz a) hp).trans
    (add_le_add (le_mul_of_one_le_right zero_le (one_le_expo hβ (le_max_right _ _)))
      (mul_le_mul_right (h a ha) _))

theorem WeightedOn.lip (h : WeightedOn P p β T (Z-Y) C)
    (hz : Measurable Z) (hy : Measurable Y) (hf : LipschitzWith L f) :
    WeightedOn P p β T (f ∘ Z - f ∘ Y) (L*C) := by
  intro a ha
  rw [mul_assoc]
  exact (pnorm_lip hf (pt_meas hz a) (pt_meas hy a) p).trans (mul_le_mul_right (h a ha) _)

/-- Lipschitz factor of one Picard step. -/
def contraction (ν : Measure ℝ) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (p : ℝ) (μ : Measure ℝ) (β : ℝ) : ℝ≥0∞ :=
  youngFactor ν G κ p μ β * e.Lσ + laplace μ β (mass G) * e.Lb

def intercept (ν : Measure ℝ) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (p : ℝ) (μ : Measure ℝ) (β : ℝ) :=
  ‖e.η‖ₑ + youngFactor ν G κ p μ β * ‖e.σ 0‖ₑ + laplace μ β (mass G) * ‖e.b 0‖ₑ

theorem intercept_finite (hw : ξ.White) (b : KernelData G κ) (e : Equation) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) (hβ : 0 ≤ β) (T : ℝ) :
    intercept ξ.ν G κ e p (during T) β ≠ ∞ := by
  have h := youngFactor_finite hw hp hm
    (youngCost_finite b.toLinearData (by linarith) hg hβ T)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,
    ENNReal.mul_ne_top h eNorm_ne_top⟩,ENNReal.mul_ne_top
    (laplace_finite (during_le T) hβ (b.drift T)) eNorm_ne_top⟩

theorem contraction_decay [IsSFiniteKernel G] (hw : ξ.White) (b : KernelData G κ) (e : Equation)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) (T : ℝ) :
    Tendsto (contraction ξ.ν G κ e p (during T)) atTop (𝓝 0) := by
  have hn := youngFactor_decay hw b.meas hp hm (during_le T)
    (youngCost_finite b.toLinearData (by linarith) hg (le_refl 0) T)
  have hd := laplace_local (during_le T) (mass_meas G) (b.drift T)
  have h := (en_mul_zero (C := e.Lσ) ENNReal.coe_ne_top hn).add
    (en_mul_zero (C := e.Lb) ENNReal.coe_ne_top hd)
  unfold contraction
  simpa only [add_zero,mul_comm (e.Lσ:ℝ≥0∞),mul_comm (e.Lb:ℝ≥0∞)] using h

end BJ2026
