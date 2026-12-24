module

public import BJ2026.BoundedRosenthal

/-!
# Removing deterministic cutoffs

Approximate in the mean-square domain and use Fatou only on the output.
Every truncated right-hand side is bounded by the original one, including
when the original pth moment is infinite.
-/

@[expose] public section
open MeasureTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal Topology
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {I : Ω → ℝ}

def exhaust (ξ : Noise d P) (n : ℕ) : Box ξ := by
  let _ := ξ.sigmaFinite
  exact ⟨n,spanningSets volume n,spanningSets ξ.ν n,measurableSet_spanningSets _ _,
    measurableSet_spanningSets _ _,(measure_spanningSets_lt_top _ _).ne,
    (measure_spanningSets_lt_top _ _).ne⟩

def clip (n : ℕ) (x : ℝ) := if |x| ≤ n then x else 0

def localized (ξ : Noise d P) (R : MarkField d Ω) (n : ℕ) : MarkField d Ω :=
  fun ω => (exhaust ξ n).all.indicator (fun a => clip n (R ω a))

theorem localized_bounded (hp : ξ.RealPredictable R) (n : ℕ) :
    BoundedMark ξ (localized ξ R n) (exhaust ξ n).all n := by
  have hm : Measurable (clip n) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  refine ⟨pred_restrict (hp.realtest hm) ((exhaust ξ n).measurable _ _),
    (exhaust ξ n).measurable _ _,(exhaust ξ n).finite _ _,by positivity,?_,?_⟩
  · intro ω a
    by_cases ha : a ∈ (exhaust ξ n).all
    · by_cases hb : |R ω a| ≤ n <;> simp [localized,ha,clip,hb]
    · simp [localized,ha]
  · intro ω a ha
    exact indicator_of_notMem ha _

theorem localized_cases (ξ : Noise d P) (R : MarkField d Ω) (n : ℕ) (ω : Ω) (a : Mark d) :
    localized ξ R n ω a = 0 ∨ localized ξ R n ω a = R ω a := by
  by_cases ha : a ∈ (exhaust ξ n).all
  · by_cases hb : |R ω a| ≤ n <;> simp [localized,ha,clip,hb]
  · simp [localized,ha]

theorem localized_eventually (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω)
    (a : Mark d) (ha : 0 < a.1.1) :
    ∀ᶠ n in atTop, localized ξ R n ω a = R ω a := by
  let _ := ξ.sigmaFinite
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show a.1.2 ∈ ⋃ i, spanningSets volume i by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show a.2 ∈ ⋃ i, spanningSets ξ.ν i by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨t,ht⟩ := exists_nat_ge a.1.1
  obtain ⟨b,hb⟩ := exists_nat_ge |R ω a|
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j,
    eventually_ge_atTop t,eventually_ge_atTop b] with n hn hn' hnt hnb
  have hm : a ∈ (exhaust ξ n).all :=
    ⟨⟨⟨ha,by simpa [exhaust] using ht.trans (Nat.cast_le.mpr hnt)⟩,spanningSets_mono hn hi⟩,
      spanningSets_mono hn' hj⟩
  rw [localized,indicator_of_mem hm,clip,ite_eq_left (hb.trans (Nat.cast_le.mpr hnb))]

theorem localized_cost {p : ℝ} (hp : 0 < p) (ξ : Noise d P) (R : MarkField d Ω) (n : ℕ) :
    markedCost ξ (localized ξ R n) p ≤ markedCost ξ R p := by
  have ht (ω) (q : ℝ) (hq : 0 < q) :
      moment ξ.intensity q (localized ξ R n ω) ≤ moment ξ.intensity q (R ω) := by
    refine lintegral_mono fun a => ENNReal.rpow_le_rpow ?_ hq.le
    rcases localized_cases ξ R n ω a with h | h <;> simp [h]
  exact add_le_add (lintegral_mono fun ω =>
    ENNReal.rpow_le_rpow (ht ω 2 (by norm_num)) (by positivity))
    (lintegral_mono fun ω => ht ω p hp)

theorem localized_limit (hp : ξ.RealPredictable R)
    (h₂ : (∫⁻ ω, moment ξ.intensity 2 (R ω) ∂P) ≠ ∞) :
    Tendsto (fun n => ∫⁻ ω, ∫⁻ a, ‖localized ξ R n ω a - R ω a‖ₑ ^ (2:ℝ)
      ∂ξ.intensity ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  let Q := P.prod ξ.intensity
  let E (n : ℕ) (z : Ω × Mark d) := ‖localized ξ R n z.1 z.2 - R z.1 z.2‖ₑ ^ (2:ℝ)
  let A (z : Ω × Mark d) := ‖R z.1 z.2‖ₑ ^ (2:ℝ)
  have hm (n) : Measurable (E n) :=
    ((localized_bounded hp n).pred.difference hp).measurable.eNorm.pow_const _
  have hb (n) : E n ≤ᵐ[Q] A := by
    filter_upwards with z
    rcases localized_cases ξ R n z.1 z.2 with he | he <;>
      simp [E,A,he]
  have hf : (∫⁻ z, A z ∂Q) ≠ ∞ := by
    rw [lintegral_prod A (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable]
    exact h₂
  have hpos : ∀ᵐ a ∂ξ.intensity, 0 < a.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  have ht : ∀ᵐ z ∂Q, Tendsto (fun n => E n z) atTop (𝓝 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpos] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [localized_eventually ξ R z.1 z.2 hz] with n hn
    simp [E,hn]
  have H := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) A hm hb hf ht
  rw [lintegral_zero] at H
  apply H.congr
  intro n
  exact lintegral_prod _ (hm n).aemeasurable

theorem moment_fatou {X : ℕ → Ω → ℝ} {p : ℝ} {C : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (X n) P) (hl : TendstoInMeasure P X atTop I)
    (hc : ∀ n, moment P p (X n) ≤ C) :
    moment P p I ≤ C := by
  obtain ⟨v,_,hv⟩ := hl.exists_seq_tendsto_ae
  let f (n : ℕ) (ω : Ω) := ‖X (v n) ω‖ₑ ^ p
  have hf (n) : AEMeasurable (f n) P := (hm _).eNorm.pow_const _
  calc
    _ = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hv] with ω hω
      exact (hω.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hf
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall fun n => hc (v n)).frequently

/-- The marked compensated Rosenthal bound with a universal constant. -/
theorem compensatedRosenthal {p δ : ℝ} (hp₂ : 2 ≤ p) (hd : Layer.Scale p δ)
    (hR : ξ.RealPredictable R) (h₂ : (∫⁻ ω, moment ξ.intensity 2 (R ω) ∂P) ≠ ∞)
    (hi : ξ.CompensatedL2 R I) :
    moment P p I ≤ (2 * Layer.cost p δ) * markedCost ξ R p := by
  have hp : 0 < p := by linarith
  have hm (n) := (localized_bounded hR n).compensated.1
  have hl := localized_limit hR h₂
  have ht : TendstoInMeasure P (fun n => ξ.centered (localized ξ R n)) atTop I := by
    apply measure_of_square_limit hm hi.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) (fun n =>
        hi.2.2 (localized_bounded hR n).pred (localized_bounded hR n).first)
  exact moment_fatou hm ht fun n => ((localized_bounded hR n).moment_bound hp hd).trans
    (mul_le_mul_right (localized_cost hp ξ R n) _)

end BJ2026
