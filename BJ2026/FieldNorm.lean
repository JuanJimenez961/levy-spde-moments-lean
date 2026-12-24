module

public import BJ2026.Translations
public import WavePLC.Versions

/-!
# Pointwise moment norms and mean-square continuity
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


/-- The extended moment norm is used before its finiteness is known. -/
def pnorm (P : Measure Ω) (p : ℝ) (F : Ω → ℝ) := eLpNorm F (ENNReal.ofReal p) P

variable {f g : Ω → ℝ} {b : ℝ → ℝ} {L : ℝ≥0}

theorem pnorm_eq (hp : 0 < p) (hf : AEMeasurable f P) :
    pnorm P p f = moment P p f ^ p⁻¹ := by
  rw [pnorm,eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,one_div]
  rfl

theorem pnorm_pow (hp : 0 < p) (hf : AEMeasurable f P) :
    pnorm P p f ^ p = moment P p f := by
  rw [pnorm_eq hp hf, ← ENNReal.rpow_mul,inv_mul_cancel₀ hp.ne',ENNReal.rpow_one]

theorem pnorm_le (hp : 0 < p) (hf : AEMeasurable f P) :
    pnorm P p f ≤ C ↔ moment P p f ≤ C ^ p := by
  rw [← pnorm_pow hp hf,ENNReal.rpow_le_rpow_iff hp]

theorem pnorm_zero (P : Measure Ω) (p : ℝ) : pnorm P p 0 = 0 := eLpNorm_zero

theorem pnorm_congr (p : ℝ) (h : f =ᵐ[P] g) :
    pnorm P p f = pnorm P p g := eLpNorm_congr_ae h

theorem pnorm_const [IsProbabilityMeasure P] (hp : 0 < p) (c : ℝ) :
    pnorm P p (fun _ => c) = ‖c‖ₑ := by
  rw [pnorm,eLpNorm_const' _ (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    measure_univ,ENNReal.one_rpow,mul_one]

theorem pnorm_add (hp : 1 ≤ p) (f g : Ω → ℝ) :
    pnorm P p (f+g) ≤ pnorm P p f + pnorm P p g :=
  eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)

theorem pnorm_sub (hp : 1 ≤ p) (f g : Ω → ℝ) :
    pnorm P p (f-g) ≤ pnorm P p f + pnorm P p g :=
  eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)

theorem pnorm_lower [IsProbabilityMeasure P] (h : q ≤ p) :
    pnorm P q f ≤ pnorm P p f :=
  eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h)

theorem pnorm_lip (hb : LipschitzWith L b) (hf : Measurable f) (hg : Measurable g) (p : ℝ) :
    pnorm P p (b ∘ f - b ∘ g) ≤ L * pnorm P p (f-g) := by
  have hm := hb.continuous.measurable
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f-g) (c := L)
    ((hm.comp hf).sub (hm.comp hg)).aestronglyMeasurable
    (ae_of_all P fun ω => hb.norm_sub_le (f ω) (g ω)) (ENNReal.ofReal p)
  simpa only [pnorm,ENNReal.ofReal_coe_nnreal] using hh

theorem pnorm_growth [IsProbabilityMeasure P] (hb : LipschitzWith L b)
    (hf : Measurable f) (hp : 1 ≤ p) :
    pnorm P p (b ∘ f) ≤ ‖b 0‖ₑ + L * pnorm P p f := by
  have hh := pnorm_lip hb hf (show Measurable (0 : Ω → ℝ) from measurable_zero) p (P := P)
  rw [sub_zero] at hh
  have h := pnorm_add (P := P) hp (b ∘ (0 : Ω → ℝ)) (b ∘ f - b ∘ (0 : Ω → ℝ))
  rw [add_sub_cancel,show b ∘ (0 : Ω → ℝ) = (fun _ => b 0) by rfl,
    pnorm_const (by linarith : 0 < p)] at h
  exact h.trans (add_le_add le_rfl hh)

theorem en_mul_zero {ι : Type*} {l : Filter ι} {F : ι → ℝ≥0∞}
    (hc : C ≠ ∞) (h : Tendsto F l (𝓝 0)) :
    Tendsto (fun i => C * F i) l (𝓝 0) := by
  simpa using ENNReal.Tendsto.mul (tendsto_const_nhds (x := C))
    (Or.inr (by simp)) h (Or.inr hc)

theorem en_zero_le {ι : Type*} {l : Filter ι} {F H : ι → ℝ≥0∞}
    (h : Tendsto H l (𝓝 0)) (hl : ∀ᶠ i in l, F i ≤ H i) :
    Tendsto F l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) hl

abbrev pt (Z : LevyIntegration.Field d Ω) (a : ST d) := fun ω => Z (a,ω)

theorem pt_meas (hz : Measurable Z) (a : ST d) : Measurable (pt Z a) :=
  hz.comp measurable_prodMk_left

/-- Continuity on all space-time, using the initial value at negative times. -/
def MeanContinuous (P : Measure Ω) (Z : LevyIntegration.Field d Ω) :=
  ∀ a : ST d, Tendsto (fun u => pnorm P 2 (pt Z u - pt Z a)) (𝓝 a) (𝓝 0)

/-- Boundedness on a finite horizon. -/
def BoundedP (P : Measure Ω) (p : ℝ) (Z : LevyIntegration.Field d Ω) :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a : ST d, a.1 ≤ T → pnorm P p (pt Z a) ≤ C

theorem MeanContinuous.comp (h : MeanContinuous P Z) (hz : Measurable Z)
    (hb : LipschitzWith L b) : MeanContinuous P (b ∘ Z) :=
  fun a => en_zero_le (en_mul_zero ENNReal.coe_ne_top (h a) (C := L))
    (Eventually.of_forall fun u => pnorm_lip hb (pt_meas hz u) (pt_meas hz a) 2)

theorem BoundedP.comp [IsProbabilityMeasure P] (h : BoundedP P p Z) (hz : Measurable Z)
    (hp : 1 ≤ p) (hb : LipschitzWith L b) : BoundedP P p (b ∘ Z) := by
  intro T hT
  obtain ⟨c,hc,h⟩ := h T hT
  exact ⟨‖b 0‖ₑ + L*c,ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hc⟩,
    fun a ha => (pnorm_growth hb (pt_meas hz a) hp).trans
      (add_le_add le_rfl (mul_le_mul_right (h a ha) _))⟩

end BJ2026
