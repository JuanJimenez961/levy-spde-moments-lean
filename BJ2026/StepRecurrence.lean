module

public import BJ2026.StepInterval
public import BJ2026.RowConsequences

/-!
# The finite interval recurrence for successive approximations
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


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

def recurrenceConstant (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (p T : ℝ) (K : ℝ≥0∞) :=
  (2:ℝ≥0∞) ^ (p-1) *
    max (noiseConstant ξ G κ p T * (e.Lσ : ℝ≥0∞)^p)
      (driftMass G T ^ (p-1) * (e.Lb : ℝ≥0∞)^p * K)

def recurrenceKernel (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p r : ℝ) :=
  kPower G κ 2 r + kPower G κ p r + 1

theorem recurrenceConstant_finite (hw : ξ.White) (b : KernelData G κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hK : K ≠ ∞) (T : ℝ) (e : Equation) :
    recurrenceConstant ξ G κ e p T K ≠ ∞ := by
  have hp' : 0 ≤ p := by linarith
  have hp₁ : 0 ≤ p-1 := by linarith
  have hn : noiseConstant ξ G κ p T ≠ ∞ :=
    ENNReal.mul_ne_top (rosConstant_finite hw hp hm)
      (max_lt ENNReal.one_lt_top ((ENNReal.rpow_ne_top_of_nonneg (by linarith : 0 ≤ p/2-1)
        (b.linear.finite T)).lt_top)).ne
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp₁ (by simp)) (max_lt ?_ ?_).ne
  · exact (ENNReal.mul_ne_top hn (ENNReal.rpow_ne_top_of_nonneg hp' ENNReal.coe_ne_top)).lt_top
  · exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp₁ (b.drift T))
      (ENNReal.rpow_ne_top_of_nonneg hp' ENNReal.coe_ne_top)) hK).lt_top

variable [IsSFiniteKernel G]

theorem recurrenceKernel_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hk : Measurable κ) (p : ℝ) : Measurable (recurrenceKernel G κ p) :=
  ((kPower_meas G hk 2).add (kPower_meas G hk p)).add measurable_const

theorem recurrenceKernel_finite (b : LinearData G κ) (hg : LocMoment G κ p) (T : ℝ) :
    (∫⁻ r, recurrenceKernel G κ p r ∂during T) ≠ ∞ := by
  unfold recurrenceKernel
  rw [lintegral_add_right _ (measurable_const (a := (1:ℝ≥0∞))),
    lintegral_add_left (kPower_meas G b.meas _),lintegral_const,during_mass,one_mul]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨b.linear.finite _,hg.finite _⟩,
    ENNReal.ofReal_ne_top⟩

theorem Step.recurrence (s : Step ξ G κ e Z U) (s' : Step ξ G κ e Y V)
    (hw : ξ.White) (b : KernelData G κ) (hz : Regular ξ Z) (hy : Regular ξ Y)
    (hp : 2 ≤ p) (ha : a.1 ≤ T) (hK : K ≠ ∞) (hk : ∀ r ∈ Ioc 0 T, mass G r ≤ K)
    (hm : Measurable M) (hC : C ≠ ∞) (hc : ∀ r ∈ Ioo 0 a.1, M r ≤ C)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt (Z-Y) u) ≤ M u.1) :
    pnorm P p (pt (U-V) a) ^ p ≤ recurrenceConstant ξ G κ e p T K *
      ∫⁻ r, M r ^ p * recurrenceKernel G κ p (a.1-r) ∂during a.1 := by
  let _ := ξ.isProbability
  obtain ⟨W,hW,he⟩ := s.difference s' hw b hz.pred hy.pred hz.bound hy.bound
  have hp₁ : 1 ≤ p := by linarith
  have hU := hW.interval_lip hw b.toLinearData hz.pred hy.pred e.noiseLip hp ha hm hC hc h
  have hV := drift_interval_lip (G := G) hz.pred.measurable hy.pred.measurable
    e.driftLip hp₁ ha hm h
  have hd := hV.trans (mul_le_mul_right (drift_interval_mass (G := G) ha hK hk
    (fun r => M r ^ p)) _)
  rw [← mul_assoc] at hd
  rw [pnorm_congr p (he a),recurrenceConstant,mul_assoc]
  refine (ENNReal.rpow_le_rpow (pnorm_add hp₁ _ _) (by linarith : 0 ≤ p)).trans
    ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp₁).trans (mul_le_mul_right ?_ _))
  simp only [recurrenceKernel,mul_add _ _ (1:ℝ≥0∞),mul_one]
  rw [lintegral_add_right _ (hm.pow_const p),mul_add]
  exact add_le_add (hU.trans (mul_le_mul_left (le_max_left _ _) _))
    (hd.trans (mul_le_mul_left (le_max_right _ _) _))

end BJ2026
