module

public import BJ2026.FirstStep
public import BJ2026.Upper
public import BJ2026.WeightedSpace

/-!
# The initial increment and the exact contraction factor in Theorem 5.6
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

theorem weightedNorm_congr (h : ∀ a : ST d, 0 ≤ a.1 → pt Z a =ᵐ[P] pt Y a) (p β : ℝ) :
    weightedNorm P p β Z = weightedNorm P p β Y := by
  refine iSup_congr fun a => iSup_congr fun ha => ?_
  rw [pnorm_congr p (h a ha)]

theorem weightedNorm_smul (P : Measure Ω) (c p β : ℝ) (Z : LevyIntegration.Field d Ω) :
    weightedNorm P p β (c • Z) = ‖c‖ₑ * weightedNorm P p β Z := by
  simp only [weightedNorm,ENNReal.mul_iSup]
  refine iSup_congr fun a => iSup_congr fun _ => ?_
  change expo (-β) a.1 * eLpNorm (c • pt Z a) (ENNReal.ofReal p) P = _
  rw [eLpNorm_const_smul,mul_left_comm]
  rfl

theorem weightedNorm_const [IsProbabilityMeasure P] (hp : 0 < p) (hβ : 0 ≤ β)
    (c : ℝ) : weightedNorm (d := d) P p β (fun _ => c) = ‖c‖ₑ := by
  apply le_antisymm
  · exact weightedNorm_le.mpr fun _ ha => (pnorm_const hp c).le.trans
      (le_mul_of_one_le_right zero_le (one_le_expo hβ ha))
  simpa only [expo,mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one,pt,pnorm_const hp] using
    weightedNorm_bound P p β (fun _ => c) ((0,0) : ST d) le_rfl

theorem weightedNorm_sub (hp : 1 ≤ p) (Z Y : LevyIntegration.Field d Ω) :
    weightedNorm P p β (Z-Y) ≤ weightedNorm P p β Z + weightedNorm P p β Y := by
  apply weightedNorm_le.mpr
  intro a ha
  rw [add_mul]
  exact (pnorm_sub hp (pt Z a) (pt Y a)).trans (add_le_add
    (weightedNorm_bound P p β Z a ha) (weightedNorm_bound P p β Y a ha))

theorem weightedNorm_lip (hz : Measurable Z) (hy : Measurable Y)
    (hf : LipschitzWith L f) (p β : ℝ) :
    weightedNorm P p β (f ∘ Z - f ∘ Y) ≤ L * weightedNorm P p β (Z-Y) := by
  apply weightedNorm_le.mpr
  intro a ha
  rw [mul_assoc]
  exact (pnorm_lip hf (pt_meas hz a) (pt_meas hy a) p).trans
    (mul_le_mul_right (weightedNorm_bound P p β (Z-Y) a ha) _)

variable [IsSFiniteKernel G]

theorem Additive.weighted (h : Additive ξ G κ V) (hw : ξ.White) (b : LinearData G κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hβ : 0 < β)
    (ha : youngCost G κ p dt β ≠ ∞) : weightedNorm P p β V ≠ ∞ := by
  let _ := ξ.isProbability
  exact stochasticYoung_finite h hw b (predictable_constant _ _) hp hm hβ ha
    ((weightedNorm_const (zero_lt_two.trans_le hp) hβ.le 1).trans_ne eNorm_ne_top)

theorem Picard.weighted_first (h : Picard ξ G κ e X) (b : KernelData G κ)
    (hv : Additive ξ G κ V) (hb : e.b = 0) (p β : ℝ) :
    weightedNorm P p β (increments X 0) = ‖e.σ e.η‖ₑ * weightedNorm P p β V := by
  rw [← weightedNorm_smul]
  apply weightedNorm_congr
  intro a _
  change pt (increments X 0) a =ᵐ[P] fun ω => e.σ e.η * pt V a ω
  simpa only [hb,Pi.zero_apply,zero_mul,add_zero] using
    h.first b hv a

theorem Step.weighted_difference (s : Step ξ G κ e Z U) (s' : Step ξ G κ e Y V)
    (hw : ξ.White) (b : KernelData G κ) (hb : e.b = 0)
    (hz : ξ.Predictable Z) (hy : ξ.Predictable Y) (hz' : BoundedP P 2 Z)
    (hy' : BoundedP P 2 Y) : Stochastic ξ G κ (e.σ ∘ Z - e.σ ∘ Y) (U-V) := by
  obtain ⟨W,hW,he⟩ := s.difference s' hw b hz hy hz' hy'
  intro a
  have ha : pt (U-V) a =ᵐ[P] pt W a := by
    have hd : pt (drift G (e.b ∘ Z - e.b ∘ Y)) a = 0 := by
      funext ω
      simp [hb,drift,avg,causal,pt]
    simpa only [hd,add_zero] using he a
  exact ⟨(hW a).1,(hW a).2.congr_right ha.symm⟩

theorem Step.weighted_lip (s : Step ξ G κ e Z U) (s' : Step ξ G κ e Y V)
    (hw : ξ.White) (b : KernelData G κ) (hb : e.b = 0)
    (hz : ξ.Predictable Z) (hy : ξ.Predictable Y) (hz' : BoundedP P 2 Z)
    (hy' : BoundedP P 2 Y) (hp : 2 ≤ p) (hβ : 0 < β)
    (hf : weightedNorm P p β (Z-Y) ≠ ∞) :
    weightedNorm P p β (U-V) ≤ youngFactor ξ.ν G κ p dt β *
      weightedNorm P p β (e.σ ∘ Z - e.σ ∘ Y) ∧
    weightedNorm P p β (U-V) ≤ contraction ξ.ν G κ e.noDrift p dt β *
      weightedNorm P p β (Z-Y) := by
  have hl := weightedNorm_lip (P := P) hz.measurable hy.measurable e.noiseLip p β
  have hm := e.noiseLip.continuous.measurable
  have hf' := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) hl
  have h := stochasticYoung (s.weighted_difference s' hw b hb hz hy hz' hy') hw
    b.toLinearData ((predictable_comp hz hm).sub (predictable_comp hy hm)) hp hβ hf'
  have hp' := zero_lt_two.trans_le hp
  rw [← youngFactor_pow hp',← ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
    ENNReal.rpow_le_rpow_iff hp'] at h
  refine ⟨h,h.trans ?_⟩
  simp only [contraction,Equation.noDrift,ENNReal.coe_zero,mul_zero,add_zero,mul_assoc]
  exact mul_le_mul_right hl _

end BJ2026
