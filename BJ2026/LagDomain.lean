module

public import BJ2026.MeasureClosure
public import BJ2026.Fundamental
public import BJ2026.IntegralMoments

/-!
# Stochastic convolution with a locally bounded predictable input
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


variable {V : LevyIntegration.Field d Ω} {M : ℝ → ℝ≥0∞}

open WavePLC (strictPast)

omit [MeasurableSpace Ω] in
theorem past_section (Z : LevyIntegration.Field d Ω) (a u : ST d) :
    pt (strictPast Z a) u = if u.1 ∈ Ioo 0 a.1 then pt Z u else 0 := by
  funext ω
  by_cases h : u.1 ∈ Ioo 0 a.1 <;> simp only [pt,strictPast,Set.indicator,mem_ofPred_eq] <;>
    simp [← mem_Ioo,h]

theorem past_envelope (hp : 0 < p) (hz : Measurable Z)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ M u.1) :
    Envelope P p (strictPast Z a) M := by
  refine ae_of_all _ fun s y => ?_
  change moment P p (pt (strictPast Z a) (s,y)) ≤ _
  rw [past_section]
  split
  · exact (pnorm_le hp (pt_meas hz _).aemeasurable).mp (h _ ‹_›)
  · rw [← pnorm_pow hp measurable_zero.aemeasurable,pnorm_zero,ENNReal.zero_rpow_of_pos hp]
    exact zero_le

omit [MeasurableSpace Ω] in
theorem past_lift (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (a : ST d) : lift (lag G a) κ (strictPast Z a) = lift (lag G a) κ Z := by
  ext z
  by_cases hs : z.1.1 ∈ Ioo 0 a.1
  · simp [lift,liftIntegrand,strictPast,hs.1,hs.2]
  · simp [lift,lag_out hs]

omit [MeasurableSpace Ω] in
theorem past_mass (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (a : ST d) : liftMass (lag G a) κ (strictPast Z a) = liftMass (lag G a) κ Z := by
  ext z
  by_cases hs : z.1.1 ∈ Ioo 0 a.1
  · simp [liftMass,liftIntegrand,strictPast,hs.1,hs.2]
  · simp [liftMass,lag_out hs]

theorem BoundedP.before (hb : BoundedP P p Z) (t : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : ST d, u.1 ≤ t → pnorm P p (pt Z u) ≤ C := by
  obtain ⟨C,hC,h⟩ := hb (max 1 t) (lt_sup_of_lt_left zero_lt_one)
  exact ⟨C,hC,fun u hu => h u (hu.trans (le_max_right _ _))⟩

theorem BoundedP.sub (hp : 1 ≤ p) (hz : BoundedP P p Z) (hy : BoundedP P p Y) :
    BoundedP P p (Z-Y) := by
  intro T hT
  obtain ⟨C,hC,h⟩ := hz T hT
  obtain ⟨D,hD,g⟩ := hy T hT
  exact ⟨C+D,ENNReal.add_ne_top.mpr ⟨hC,hD⟩,fun a ha =>
    (pnorm_sub hp (pt Z a) (pt Y a)).trans (add_le_add (h a ha) (g a ha))⟩

theorem BoundedP.lower [IsProbabilityMeasure P] (h : q ≤ p) (hz : BoundedP P p Z) :
    BoundedP P q Z := by
  intro T hT
  obtain ⟨C,hC,hb⟩ := hz T hT
  exact ⟨C,hC,fun a ha => (pnorm_lower h).trans (hb a ha)⟩

variable [IsSFiniteKernel G]

theorem lag_plus (b : LinearData G κ) (hz : ξ.Predictable Z)
    (hb : BoundedP P 2 Z) (a : ST d) : Plus P (lag G a) κ Z := by
  let _ := ξ.isProbability
  obtain ⟨C,hC,h⟩ := hb.before a.1
  have he := past_envelope (M := fun _ => C) (a := a) (by norm_num : (0:ℝ) < 2)
    hz.measurable (fun u hu => h u hu.2.le)
  have hf := (plus_uniform b.meas (WavePLC.predictable_past hz a).measurable hC he
    (b.total a)).finite
  rw [past_mass] at hf
  exact ⟨b.meas,hz.measurable,hf⟩

theorem lag_domain (b : LinearData G κ) (hz : ξ.Predictable Z)
    (hb : BoundedP P 2 Z) (a : ST d) : LiftDomain ξ (lag G a) κ Z :=
  (lag_plus b hz hb a).dom hz

/-- Equality in the white representation, separately for each output point. -/
def Stochastic (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (Z U : LevyIntegration.Field d Ω) :=
  ∀ a : ST d, ξ.IsIntegral (lift (lag G a) κ Z) (pt U a)

theorem stochastic_exists (hw : ξ.White) (b : LinearData G κ) (hz : ξ.Predictable Z)
    (hb : BoundedP P 2 Z) : ∃ U, Stochastic ξ G κ Z U := by
  have h := lag_domain b hz hb
  choose I _ hi _ using fun a => hw.exists_integral (h a).predictable (h a).energy
  exact ⟨fun z => I z.1 z.2,hi⟩

theorem lag_sub (hw : ξ.White) (b : LinearData G κ) (hz : ξ.Predictable Z)
    (hb : BoundedP P 2 Z) (hy : ξ.Predictable Y) (hyb : BoundedP P 2 Y)
    (hu : Stochastic ξ G κ Z U) (hv : Stochastic ξ G κ Y V) :
    Stochastic ξ G κ (Z-Y) (U-V) := by
  have h := lag_domain b hz hb
  have g := lag_domain b hy hyb
  obtain ⟨A,hA⟩ := stochastic_exists hw b (hz.sub hy)
    (hb.sub (by norm_num : (1:ℝ) ≤ 2) hyb)
  intro a
  refine WavePLC.integral_of_ae_eq (hA a) ((hA a).congr_ae
    (ξ.linear (h a).predictable (g a).predictable (hu a) (hv a))
    (lift_predictable _ b.meas (hz.sub hy)) ((h a).predictable.sub (g a).predictable) ?_)
  filter_upwards [(h a).absolute,(g a).absolute] with z hz' hy'
  simp only [lift,Pi.sub_apply,← integral_sub hz' hy']
  apply integral_congr_ae
  filter_upwards with y
  simp [liftIntegrand,sub_mul]

end BJ2026
