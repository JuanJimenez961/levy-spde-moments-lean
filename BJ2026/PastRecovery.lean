module

public import BJ2026.PastRectangles

/-!
# The Poisson past is measurable in the completed filtration of the basis
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : Space d → ℝ} {X Y : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {r : ℝ}
  {D E : NoiseSet d} {N : Measure (Mark d)} {U V : Set ℝ} {k n T j : ℕ}
  {x : ℝ≥0 → ℝ} {ε δ c : ℝ} {L : NoiseSet d → ℝ≥0 → Ω → ℝ}

def spaceWindow (d k : ℕ) : NoiseSet d :=
  ⟨Metric.ball 0 (k:ℝ),measurableSet_ball,Metric.isBounded_ball⟩

theorem spaceWindow_mono (d : ℕ) : Monotone (fun k => (spaceWindow d k).region) :=
  fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h)

theorem spaceWindow_cover (z : Space d) : ∃ k, z ∈ (spaceWindow d k).region := by
  obtain ⟨k,hk⟩ := exists_nat_gt (dist z 0)
  exact ⟨k,hk⟩

theorem active_mono : Monotone (activeMarks (id : ℝ → ℝ)) := by
  intro i j hij z hz
  have hle : 1 / ((j:ℝ)+1) ≤ 1 / ((i:ℝ)+1) := by gcongr
  exact hle.trans_lt hz

theorem active_ne_zero {a : ℝ} (h : a ∈ activeMarks id k) : a ≠ 0 :=
  abs_pos.mp ((by positivity : 0 < 1 / ((k:ℝ)+1)).trans h)

theorem active_cover {a : ℝ} (ha : a ≠ 0) : ∃ k, a ∈ activeMarks id k :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (abs_pos.mpr ha)).exists

def pastCut (d : ℕ) (t : ℝ≥0) (k : ℕ) :=
  (spaceWindow d k).markSlab t (activeMarks id k)

theorem pastCut_mono (d : ℕ) (t : ℝ≥0) : Monotone (pastCut d t) :=
  fun _ _ h _ hz => ⟨⟨hz.1.1,spaceWindow_mono d h hz.1.2⟩,active_mono h hz.2⟩

theorem pastCut_union (d : ℕ) (t : ℝ≥0) :
    ⋃ k, pastCut d t k = {a : Mark d | 0 < stamp a ∧ stamp a ≤ t ∧ a.2 ≠ 0} := by
  ext a
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact ⟨hk.1.1.1,hk.1.1.2,active_ne_zero hk.2⟩
  · rintro ⟨hp,ht,hz⟩
    obtain ⟨i,hi⟩ := spaceWindow_cover a.1.2
    obtain ⟨j,hj⟩ := active_cover hz
    exact mem_iUnion.mpr ⟨max i j,⟨⟨hp,ht⟩,spaceWindow_mono d (le_max_left _ _) hi⟩,
      active_mono (le_max_right _ _) hj⟩

theorem marks_nonzero_ae (ξ : Noise d P) : ∀ᵐ ω ∂P, ∀ᵐ a ∂ξ.N ω, a.2 ≠ 0 := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  let A := (univ : Set (ST d)) ×ˢ ({0} : Set ℝ)
  have ha : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hz : ξ.intensity (positivePart A) = 0 := by
    rw [measure_congr (positivePart_intensity ξ A),intensity,Measure.prod_prod,ξ.noZero,mul_zero]
  have hm := positivePart_meas ha
  have he : (∫⁻ ω, ξ.N ω (positivePart A) ∂P) = 0 := by
    simpa [hz] using ξ.mean_count 0 (A := univ) MeasurableSet.univ hm
      (fun _ h => h.2) (hz.trans_ne ENNReal.zero_ne_top)
  filter_upwards [(lintegral_eq_zero_iff ((Measure.measurable_coe hm).comp ξ.measurable)).mp he,
    positivePart_sample ξ A] with ω hω heq
  have hh : ξ.N ω A = 0 := (measure_congr heq).symm.trans hω
  rw [ae_iff]
  exact measure_mono_null (fun a h => show a ∈ A from ⟨mem_univ _,not_not.mp h⟩) hh

theorem BasisPaths.past_count (h : BasisPaths ξ L) (hw : ξ.White)
    (t : ℝ≥0) {A : Set (Mark d)} (ha : MeasurableSet A) :
    EventuallyMeasurable (whitePast L t) (ae P)
      (fun ω => ξ.N ω (A ∩ pastRegion d t)) := by
  have hm : EventuallyMeasurable (whitePast L t) (ae P)
      (fun ω => ⨆ j, ξ.N ω (A ∩ pastCut d t j)) := by
    apply Measurable.iSup
    exact fun j => h.restrict_count hw (spaceWindow d j) t j ha
  have hmono : Monotone (fun j => A ∩ pastCut d t j) :=
    fun _ _ hle => inter_subset_inter_right A (pastCut_mono d t hle)
  apply hm.congr
  filter_upwards [ξ.positiveTimes,marks_nonzero_ae ξ] with ω hp hz
  rw [← hmono.measure_iUnion,← inter_iUnion,pastCut_union]
  have ht : ∀ᵐ a ∂ξ.N ω, 0 < stamp a := by
    rw [ae_iff]
    exact measure_mono_null (fun a ha => le_of_not_gt ha) hp
  apply measure_congr
  filter_upwards [ht,hz] with a ha he
  simp [pastRegion,ha,he]

theorem BasisPaths.poisson_le (h : BasisPaths ξ L) (hw : ξ.White) (t : ℝ≥0) :
    observedSigma ξ (pastRegion d t) ≤ eventuallyMeasurableSpace (whitePast L t) (ae P) := by
  apply Measurable.comap_le
  apply Measure.measurable_of_measurable_coe
  intro B hb
  simp only [Measure.restrict_apply hb]
  exact h.past_count hw t hb

end BJ2026
