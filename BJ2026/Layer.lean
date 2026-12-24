module

public import BJ2026.Moments
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Integrating a distributional inequality

Work with a finite cutoff until the term involving the unknown moment
has been absorbed. In particular the argument allows infinite values.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BJ2026.Layer

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Z}

def tail (P : Measure Ω) (U : Ω → ℝ≥0∞) (t : ℝ) :=
  P {ω | ENNReal.ofReal t < U ω}

theorem tail_meas (P : Measure Ω) (U : Ω → ℝ≥0∞) : Measurable (tail P U) :=
  Antitone.measurable (fun _ _ h => measure_mono fun _ hw =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hw : Antitone (tail P U))

def cut (P : Measure Ω) (U : Ω → ℝ≥0∞) (T : ℝ) :=
  ∫⁻ ω, min (ENNReal.ofReal T) (U ω) ∂P

theorem length (T : ℝ) (u : ℝ≥0∞) :
    volume.restrict (Ioo 0 T) {t : ℝ | ENNReal.ofReal t < u} = min (ENNReal.ofReal T) u := by
  rw [Measure.restrict_apply (measurableSet_lt (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) measurable_const)]
  by_cases hu : u = ∞
  · subst u
    simp [ENNReal.ofReal_lt_top, Real.volume_Ioo]
  · have he : {t : ℝ | ENNReal.ofReal t < u} ∩ Ioo 0 T = Ioo 0 (min T u.toReal) := by
      ext t
      simp only [mem_inter_iff,mem_ofPred,mem_Ioo,lt_min_iff]
      exact ⟨fun h => ⟨h.2.1,h.2.2,(ENNReal.ofReal_lt_iff_lt_toReal h.2.1.le hu).mp h.1⟩,
        fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le hu).mpr h.2.2,h.1,h.2.1⟩⟩
    rw [he,Real.volume_Ioo,sub_zero,ENNReal.ofReal_min,ENNReal.ofReal_toReal hu]

theorem layer [SFinite P] {U : Ω → ℝ≥0∞} (hm : Measurable U) (T : ℝ) :
    (∫⁻ t in Ioo 0 T, tail P U t) = cut P U T := by
  let g (t : ℝ) (ω : Ω) := if ENNReal.ofReal t < U ω then (1:ℝ≥0∞) else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt (measurable_fst.ennreal_ofReal)
      (hm.comp measurable_snd)) measurable_const measurable_const
  have he (t) : tail P U t = ∫⁻ ω, g t ω ∂P := by
    rw [tail, ← setLIntegral_one, ← lintegral_indicator
      (measurableSet_lt measurable_const hm)]
    simp [indicator,g]
  simp_rw [he]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_congr
  intro ω
  rw [← length T (U ω), ← setLIntegral_one,
    ← lintegral_indicator (measurableSet_lt (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) measurable_const)]
  simp [indicator,g]

theorem cut_le (P : Measure Ω) (U : Ω → ℝ≥0∞) (T : ℝ) :
    cut P U T ≤ ∫⁻ ω, U ω ∂P := lintegral_mono fun _ => min_le_right _ _

theorem cut_finite (P' : Measure Ω) [IsFiniteMeasure P']
    (U : Ω → ℝ≥0∞) (T : ℝ) : cut P' U T ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := T))
    (measure_ne_top P' univ)) ?_
  rw [← lintegral_const]
  exact lintegral_mono fun _ => min_le_left _ _

theorem cut_scale (P : Measure Ω) {U : Ω → ℝ≥0∞} (hm : Measurable U)
    {b : ℝ≥0∞} (hb : 1 ≤ b) (T : ℝ) :
    cut P (fun ω => b * U ω) T ≤ b * cut P U T := by
  unfold cut
  rw [← lintegral_const_mul _ (measurable_const.min hm)]
  apply lintegral_mono
  intro ω
  simp only
  rw [mul_min_of_nonneg _ _  (zero_le : (0:ℝ≥0∞) ≤ b)]
  exact min_le_min (le_mul_of_one_le_left zero_le hb) le_rfl

theorem absorb {a u e : ℝ≥0∞} (hu : u ≠ ∞) (ha : a+a ≤ 1)
    (h : u ≤ a*u + e) : u ≤ 2*e := by
  have hf : a*u ≠ ∞ := ne_top_of_le_ne_top hu (mul_le_of_le_one_left zero_le
    ((le_self_add : a ≤ a+a).trans ha))
  have hh : a*u + a*u ≤ u := by rw [← add_mul]; exact mul_le_of_le_one_left zero_le ha
  have h' := ENNReal.le_of_add_le_add_left hf (hh.trans h)
  rw [two_mul]
  exact h.trans (add_le_add_left h' _)

theorem of_tails [IsFiniteMeasure P] [SFinite Q] {U V : Ω → ℝ≥0∞} {G : Z → ℝ≥0∞}
    {a b : ℝ≥0∞} (hu : Measurable U) (hv : Measurable V) (hg : Measurable G)
    (ha : a*b + a*b ≤ 1) (hb : 1 ≤ b)
    (h : ∀ t : ℝ, 0 < t → tail P U t ≤
      a * tail P (fun ω => b * U ω) t + tail P V t + tail Q G t) :
    (∫⁻ ω, U ω ∂P) ≤ 2 * ((∫⁻ ω, V ω ∂P) + ∫⁻ z, G z ∂Q) := by
  have H (T : ℝ) : cut P U T ≤ 2 * ((∫⁻ ω, V ω ∂P) + ∫⁻ z, G z ∂Q) := by
    apply absorb (cut_finite P U T) ha
    rw [← layer hu]
    let W := fun ω => b * U ω
    calc
      _ ≤ ∫⁻ t in Ioo 0 T, a * tail P W t + tail P V t + tail Q G t :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => h t ht.1
      _ = a * cut P W T + cut P V T + cut Q G T := by
        rw [lintegral_add_right _ (tail_meas Q G), lintegral_add_right _ (tail_meas P V),
          lintegral_const_mul _ (tail_meas P W), layer (show Measurable W from measurable_const.mul hu),
          layer hv, layer hg]
      _ ≤ _ := by
        rw [add_assoc, mul_assoc, layer hu]
        exact add_le_add (mul_le_mul_right (cut_scale P hu hb T) _)
          (add_le_add (cut_le _ _ _) (cut_le _ _ _))
  have he (ω) : U ω = ⨆ n : ℕ, min (ENNReal.ofReal n) (U ω) := by
    simp only [ENNReal.ofReal_natCast]
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  conv_lhs => arg 2; ext ω; rw [he ω]
  rw [lintegral_iSup (fun _ => measurable_const.min hu)
    (fun _ _ hij ω => min_le_min (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hij)) le_rfl)]
  exact iSup_le fun n => H n

end BJ2026.Layer
