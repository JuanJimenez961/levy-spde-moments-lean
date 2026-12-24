module

public import BJ2026.Occupancy
public import BJ2026.Approximation

/-!
# The completed Poisson filtration and Lemma 7.2

The natural filtration condition excludes additional past randomness.
No such condition is needed for the global scalar expansion of a
sigma(N)-measurable random variable.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open MeasurableSpace
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {A L : Set (Mark d)}

theorem exhaust_mono (ξ : Noise d P) : Monotone (fun j => (exhaust ξ j).all) := by
  let _ := ξ.sigmaFinite
  intro i j hi a ha
  exact ⟨⟨⟨ha.1.1.1,ha.1.1.2.trans (by simp [exhaust,hi])⟩,
    spanningSets_mono hi ha.1.2⟩,spanningSets_mono hi ha.2⟩

theorem exhaust_union (ξ : Noise d P) :
    ⋃ j, (exhaust ξ j).all = {a | 0 < stamp a} := by
  let _ := ξ.sigmaFinite
  ext a
  constructor
  · rintro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hj.1.1.1
  · intro ha
    obtain ⟨k,hk⟩ := exists_nat_ge (stamp a)
    let i := spanningSetsIndex volume a.1.2
    let j := spanningSetsIndex ξ.ν a.2
    refine mem_iUnion.mpr ⟨max (max i j) k,⟨⟨ha,?_⟩,?_⟩,?_⟩
    · simpa only [exhaust,NNReal.coe_natCast,stamp] using
        hk.trans (Nat.cast_le.mpr (le_max_right (max i j) k))
    · exact spanningSets_mono ((le_max_left i j).trans (le_max_left _ _))
        (mem_spanningSetsIndex _ _)
    · exact spanningSets_mono ((le_max_right i j).trans (le_max_left _ _))
        (mem_spanningSetsIndex _ _)

theorem count_from_void (ξ : Noise d P) (ha : MeasurableSet A) (hl : A ⊆ L) :
    EventuallyMeasurable (voidSigma ξ L) (ae P) (fun ω => ξ.N ω A) := by
  have hm : Measurable[voidSigma ξ L]
      (fun ω => ⨆ j, (exhaust ξ j).occupiedCount A ω) :=
    Measurable.iSup fun j => (exhaust ξ j).occupied_meas ha hl
  apply hm.eventuallyMeasurable_of_eventuallyEq
  have hmono : Monotone (fun j => A ∩ (exhaust ξ j).all) :=
    fun _ _ h => inter_subset_inter_right A (exhaust_mono ξ h)
  filter_upwards [ξ.positiveTimes,ae_all_iff.mpr (fun j => (exhaust ξ j).count_eq_occupied A)]
    with ω hω he
  refine Eq.trans ?_ (iSup_congr he)
  change ξ.N ω A = ⨆ j, ξ.N ω (A ∩ (exhaust ξ j).all)
  rw [← hmono.measure_iUnion,← inter_iUnion,exhaust_union]
  have h := measure_inter_add_sdiff (μ := ξ.N ω) A
    (measurableSet_lt measurable_const stamp_meas : MeasurableSet {a : Mark d | 0 < stamp a})
  have e : ξ.N ω (A \ {a | 0 < stamp a}) = 0 :=
    measure_mono_null (fun a hx => show a.1.1 ≤ (0:ℝ) from le_of_not_gt hx.2) hω
  rw [e,add_zero] at h
  exact h.symm

abbrev noiseSigma (ξ : Noise d P) := MeasurableSpace.comap ξ.N inferInstance

abbrev observedSigma (ξ : Noise d P) (L : Set (Mark d)) :=
  MeasurableSpace.comap (fun ω => (ξ.N ω).restrict L) inferInstance

theorem observed_from_void (ξ : Noise d P) (hl : MeasurableSet L) :
    observedSigma ξ L ≤ eventuallyMeasurableSpace (voidSigma ξ L) (ae P) := by
  apply Measurable.comap_le
  apply Measure.measurable_of_measurable_coe
  intro B hb
  simp only [Measure.restrict_apply hb]
  exact count_from_void ξ (hb.inter hl) inter_subset_right

theorem noise_from_void (ξ : Noise d P) :
    noiseSigma ξ ≤ eventuallyMeasurableSpace (voidSigma ξ univ) (ae P) := by
  apply Measurable.comap_le
  exact Measure.measurable_of_measurable_coe ξ.N fun _ hb => count_from_void ξ hb (subset_univ _)

/-- Full Poisson chaos expansion on the completed noise sigma-algebra. -/
theorem poisson_complete (ξ : Noise d P) {X : Lp ℝ 2 P}
    (hx : AEStronglyMeasurable[noiseSigma ξ] X P) : X ∈ scalarSpace ξ :=
  void_density ξ.measurable.comap_le (noise_from_void ξ) (fun D _ => D.void_scalar) hx

theorem poisson_chaos (ξ : Noise d P) {X : Lp ℝ 2 P}
    (hx : AEStronglyMeasurable[noiseSigma ξ] X P) :
    HasSum (fun n => multiple ξ n (scalarKernels ξ X n)) X ∧
    ‖X‖^2 = ∑' n, chaosSq (scalarKernels ξ X) n :=
  ⟨poisson_expansion (poisson_complete ξ hx),poisson_parseval (poisson_complete ξ hx)⟩

/-- Adaptedness already gives the inclusion of the past counts into F_t.
The converse up to null sets specifies the natural filtration. -/
def PoissonFiltration (ξ : Noise d P) :=
  ∀ t : ℝ≥0, ξ.F t ≤ eventuallyMeasurableSpace (observedSigma ξ (pastRegion d t)) (ae P)

theorem PoissonFiltration.expansion (h : PoissonFiltration ξ) : HasPastExpansion ξ := by
  apply void_past_dense
  intro t A ha
  obtain ⟨B,hb,he⟩ := h t A ha
  have hm : MeasurableSet (pastRegion d t) := measurableSet_le stamp_meas measurable_const
  exact EventuallyMeasurableSet.congr (observed_from_void ξ hm B hb) he

/-- Lemma 7.2. Every square-integrable predictable integrand has
divergence equal in L² to the compensated integral. -/
theorem divergenceIto (h : PoissonFiltration ξ) {R : MarkField d Ω} {I : Ω → ℝ}
    (hp : ξ.RealPredictable R)
    (hf : MemLp (Function.uncurry R) 2 (P.prod ξ.intensity))
    (hi : ξ.CompensatedL2 R I) :
    Skorohod ξ (hf.toLp _) (hi.memLp_two.toLp I) :=
  divergenceIto_of_past h.expansion ⟨hp,hf⟩ hi

theorem divergenceIto_exists (h : PoissonFiltration ξ) {R : MarkField d Ω}
    (hp : ξ.RealPredictable R)
    (hf : MemLp (Function.uncurry R) 2 (P.prod ξ.intensity)) :
    ∃ I, ∃ hi : ξ.CompensatedL2 R I, Skorohod ξ (hf.toLp _) (hi.memLp_two.toLp I) := by
  obtain ⟨I,hi⟩ := exists_compensated hp (MarkSpace.power ⟨hp,hf⟩)
  exact ⟨I,hi,divergenceIto h hp hf hi⟩

end BJ2026
