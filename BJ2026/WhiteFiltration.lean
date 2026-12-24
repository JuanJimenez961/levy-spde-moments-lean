module

public import BJ2026.PastRecovery

/-!
# Equality of the completed natural filtrations and Lemma 7.2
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

def signedMarks (A : Set (Mark d)) (N : Measure (Mark d)) :=
  (∫⁻ z in A, ENNReal.ofReal z.2 ∂N).toReal -
  (∫⁻ z in A, ENNReal.ofReal (-z.2) ∂N).toReal

theorem signedMarks_meas {A : Set (Mark d)} (ha : MeasurableSet A) :
    Measurable (signedMarks A) := by
  unfold signedMarks
  simp_rw [← lintegral_indicator ha]
  exact (Measure.measurable_lintegral (measurable_snd.ennreal_ofReal.indicator ha)).ennreal_toReal.sub
    (Measure.measurable_lintegral (measurable_snd.neg.ennreal_ofReal.indicator ha)).ennreal_toReal

theorem BasisPaths.white_le (h : BasisPaths ξ L) (t : ℝ≥0) :
    whitePast L t ≤ eventuallyMeasurableSpace (observedSigma ξ (pastRegion d t)) (ae P) := by
  refine iSup_le fun D => iSup_le fun s => iSup_le fun hs => Measurable.comap_le ?_
  let B (k : ℕ) := D.jumpBox ξ 0 k
  let Z (k : ℕ) (ω : Ω) := D.cutoffSlope ξ k * s +
    signedMarks ((B k).cell 0 s) ((ξ.N ω).restrict (pastRegion d t))
  have hm (k) : Measurable[observedSigma ξ (pastRegion d t)] (Z k) := by
    apply Measurable.add measurable_const
    exact (signedMarks_meas ((B k).measurable 0 s)).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hx := h.integral D
  have hp := (ξ.testField_predictable hx.meas).upTo s
  obtain ⟨l,_,hl⟩ := (hx.proc s).2.exists_seq_tendsto_ae
  have hlim : Measurable[observedSigma ξ (pastRegion d t)]
      (fun ω => liminf (fun j => Z (l j) ω) atTop) :=
    Measurable.liminf (fun j => hm (l j))
  apply hlim.eventuallyMeasurable_of_eventuallyEq
  filter_upwards [hl,hp.finite (hx.proc s).1] with ω he hf
  apply Eq.symm
  apply Tendsto.liminf_eq
  refine he.congr' (Eventually.of_forall fun j => ?_)
  have hi : IntegrableOn Prod.snd ((B (l j)).cell 0 s) (ξ.N ω) := by
    rw [← integrable_indicator_iff ((B (l j)).measurable _ _),← D.unit_above ξ 0 (l j) s ω]
    exact (hf.2 (l j)).1
  have hsub : (B (l j)).cell 0 s ⊆ pastRegion d t :=
    fun _ hz => hz.1.1.2.trans (show (s:ℝ) ≤ t from hs)
  dsimp only [Z,signedMarks]
  rw [D.unit_approx ξ 0,Measure.restrict_restrict_of_subset hsub,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

theorem complete_le_complete {α : Type*} {m m' : MeasurableSpace α}
    {l : Filter α} [CountableInterFilter l] (h : m ≤ eventuallyMeasurableSpace m' l) :
    eventuallyMeasurableSpace m l ≤ eventuallyMeasurableSpace m' l := by
  rintro A ⟨B,hb,he⟩
  exact EventuallyMeasurableSet.congr (h B hb) he

/-- The jumps determine the completed Poisson past, and truncation gives the converse. -/
theorem BasisPaths.filtration_eq (h : BasisPaths ξ L) (hw : ξ.White) (t : ℝ≥0) :
    eventuallyMeasurableSpace (whitePast L t) (ae P) =
      eventuallyMeasurableSpace (observedSigma ξ (pastRegion d t)) (ae P) :=
  le_antisymm (complete_le_complete (h.white_le t)) (complete_le_complete (h.poisson_le hw t))

def WhiteFiltration (ξ : Noise d P) (L : NoiseSet d → ℝ≥0 → Ω → ℝ) :=
  ∀ t : ℝ≥0, ξ.F t ≤ eventuallyMeasurableSpace (whitePast L t) (ae P)

theorem BasisPaths.filtration_iff (h : BasisPaths ξ L) (hw : ξ.White) :
    WhiteFiltration ξ L ↔ PoissonFiltration ξ := by
  unfold WhiteFiltration PoissonFiltration
  simp_rw [h.filtration_eq hw]

/-- Lemma 7.2 under the paper's natural filtration assumption on L. -/
theorem divergenceIto_ofWhite (h : BasisPaths ξ L) (hw : ξ.White) (hn : WhiteFiltration ξ L)
    {R : MarkField d Ω} {I : Ω → ℝ} (hp : ξ.RealPredictable R)
    (hf : MemLp (Function.uncurry R) 2 (P.prod ξ.intensity)) (hi : ξ.CompensatedL2 R I) :
    Skorohod ξ (hf.toLp _) (hi.memLp_two.toLp I) :=
  divergenceIto ((h.filtration_iff hw).mp hn) hp hf hi

end BJ2026
