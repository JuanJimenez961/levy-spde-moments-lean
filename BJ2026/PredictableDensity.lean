module

public import BJ2026.Past

/-!
# Density of ordered products among square-integrable predictable fields

The time coordinate is pulled back to the nonnegative half-line on
the underlying marked point space. The zero and negative parts are
null for the intensity.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open MeasurableSpace
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {R : MarkField d Ω} {I : Ω → ℝ}

theorem predMarkCoordinate (ξ : Noise d P) :
    @Measurable (Ω × Mark d) ℝ (generateFrom ξ.rectangles) (borel ℝ) (fun z => z.2.2) := by
  intro B hB
  apply measurableSet_generateFrom
  refine ⟨0,univ,{z | z.2 ∈ B},MeasurableSet.univ,?_,fun _ _ h => h,?_⟩
  · rw [← BorelSpace.measurable_eq] at hB
    exact hB.preimage measurable_snd
  · ext q
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩

theorem MarkSpace.ae_pred (h : MarkSpace ξ R) :
    AEStronglyMeasurable[generateFrom ξ.rectangles] h.vec (P.prod ξ.intensity) := by
  let g := fun q : Ω × Mark d =>
    R q.1 (((q.2.1.1.toNNReal : ℝ),q.2.1.2),q.2.2)
  have hg : Measurable[generateFrom ξ.rectangles] g :=
    h.pred.predictable.comp ((ξ.time_measurable.prodMk ξ.spatial_measurable).prodMk
      (predMarkCoordinate ξ))
  refine hg.stronglyMeasurable.aestronglyMeasurable.congr ?_
  apply EventuallyEq.trans _ h.sq.coeFn_toLp.symm
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (stamp_pos ξ)] with z hz
  change 0 < z.2.1.1 at hz
  simp only [g,Function.uncurry,Real.coe_toNNReal _ hz.le,Prod.mk.eta]

def HasPastExpansion (ξ : Noise d P) :=
  ∀ (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ξ.F t] A) (hf : P A ≠ ∞),
    indicatorConstLp 2 (ξ.F.le t _ hA) hf (1:ℝ) ∈ pastSpan ξ t

def markWindow (ξ : Noise d P) (j : ℕ) := (univ : Set Ω) ×ˢ (markCover ξ j).region

theorem markWindow_meas (ξ : Noise d P) (j : ℕ) : MeasurableSet (markWindow ξ j) :=
  MeasurableSet.univ.prod (markCover ξ j).meas

theorem markWindow_finite (ξ : Noise d P) (j : ℕ) :
    P.prod ξ.intensity (markWindow ξ j) ≠ ∞ := by
  let _ := ξ.isProbability
  rw [markWindow,Measure.prod_prod,measure_univ,one_mul]
  exact (markCover ξ j).finite

theorem markWindow_mono (ξ : Noise d P) : Monotone (markWindow ξ) :=
  fun _ _ h _ hz => ⟨hz.1,hz.2.1,monotone_spanningSets ξ.intensity h hz.2.2⟩

theorem markWindow_cover (ξ : Noise d P) :
    ∀ᵐ x ∂P.prod ξ.intensity, ∃ j, x ∈ markWindow ξ j := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (stamp_pos ξ)] with z hz
  exact ⟨_,mem_univ _,hz,mem_spanningSetsIndex ξ.intensity z.2⟩

theorem rectangle_zero (hh : HasPastExpansion ξ) {g : Lp ℝ 2 (P.prod ξ.intensity)}
    (hg : ∀ U ∈ predictableSpan ξ, ⟪U,g⟫ = 0) (j : ℕ) (E : Set (Ω × Mark d))
    (hE : E ∈ ξ.rectangles) :
    (∫ z in E ∩ markWindow ξ j, g z ∂P.prod ξ.intensity) = 0 := by
  let _ := ξ.isProbability
  obtain ⟨t,A,B,ha,hb,ht,rfl⟩ := hE
  let D : MarkCell ξ := {
    start := t
    region := B ∩ (markCover ξ j).region
    meas := hb.inter (markCover ξ j).meas
    finite := ne_top_of_le_ne_top (markCover ξ j).finite (measure_mono inter_subset_right)
    future := fun a h => ht a h.1 ((markCover ξ j).positive _ h.2) }
  have hf : P.prod ξ.intensity (A ×ˢ D.region) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) D.finite
  have h := hg _ (past_tensor D (hh t A ha (measure_ne_top _ _)))
  rw [MarkCell.vector,tensorIndicator _ _ _ _ hf,L2.inner_indicatorConstLp_one] at h
  rw [markWindow,prod_inter_prod,inter_univ]
  exact h

theorem predictable_density (hh : HasPastExpansion ξ) (h : MarkSpace ξ R) :
    h.vec ∈ predictableSpan ξ := by
  refine closedSpan_test fun g hg => ?_
  have hu : univ ∈ ξ.rectangles :=
    ⟨0,univ,univ,MeasurableSet.univ,MeasurableSet.univ,fun _ _ h => h,by simp⟩
  exact l2_pi_test ξ.rectangles_le rfl ξ.rectangles_inter hu (markWindow_meas ξ)
    (markWindow_finite ξ) (markWindow_mono ξ) (markWindow_cover ξ)
    (rectangle_zero hh (fun _ hu => inner_zero_span hg hu)) h.ae_pred

theorem divergenceIto_of_past (hh : HasPastExpansion ξ) (h : MarkSpace ξ R)
    (hi : ξ.CompensatedL2 R I) :
    Skorohod ξ h.vec (hi.memLp_two.toLp I) :=
  divergenceIto_of_span h hi (predictable_density hh h)

end BJ2026
