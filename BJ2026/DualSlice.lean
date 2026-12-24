module

public import BJ2026.ColoredClosure

/-!
# Detection of the spatial dual function by bounded deterministic tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {Z H : LevyIntegration.Field d Ω} {κ : Space d → ℝ}
    {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]

def sliceDual (P : Measure Ω) (κ : Space d → ℝ) (Z Y : Space d → Ω → ℝ) (y : Space d) :=
  ∫ p, Z y p.2 * κ (p.1-y) * Y p.1 p.2 ∂(volume.prod P)

def spatialDual (P : Measure Ω) (κ : Space d → ℝ) (Z Y : LevyIntegration.Field d Ω) (z : ST d) :=
  sliceDual P κ (timeSlice Z z.1) (timeSlice Y z.1) z.2

def dualSwap (p : ST d × (Space d × Ω)) : TestPoint d Ω :=
  (((p.1.1,p.2.1),p.2.2),p.1.2)

theorem dualSwap_preserving (d : ℕ) (P : Measure Ω) [SFinite P] :
    MeasurePreserving dualSwap ((base d).prod ((volume : Measure (Space d)).prod P))
      (testVolume d P) := by
  let ν := (volume : Measure (Space d))
  have h₁ := measurePreserving_prodAssoc dt ν (ν.prod P)
  have h₂ := (MeasurePreserving.id dt).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := ν.prod P))
  have h₃ := (measurePreserving_prodAssoc dt (ν.prod P) ν).symm _
  have h₄ := ((measurePreserving_prodAssoc dt ν P).symm _).prod (MeasurePreserving.id ν)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

theorem spatialDual_local [SFinite P] {D : Set (ST d)} (hd : MeasurableSet D)
    (a : Plus P (spaceVolume d) κ ((Prod.fst ⁻¹' D).indicator Z)) (Y : WhiteL2 d P) :
    IntegrableOn (spatialDual P κ Z Y) D (base d) ∧
    (∫ z in D, spatialDual P κ Z Y z ∂base d) = ⟪a.vec,Y⟫ := by
  let U := dualForm κ ((Prod.fst ⁻¹' D).indicator Z) Y
  have hm : Measurable U := (liftIntegrand_meas a.kernel a.meas).mul
    ((Lp.stronglyMeasurable Y).measurable.comp measurable_fst)
  have hp := dualSwap_preserving d P
  have hi : Integrable (U ∘ dualSwap) ((base d).prod (volume.prod P)) :=
    hp.integrable_comp_of_integrable (dualForm_int a Y)
  have he : D.indicator (spatialDual P κ Z Y) =
      fun z => ∫ p, (U ∘ dualSwap) (z,p) ∂(volume.prod P) := by
    ext1 z
    by_cases h : z ∈ D
    · simp [U,dualForm,liftIntegrand,dualSwap,spatialDual,sliceDual,
        timeSlice,indicator,h]
    simp [U,dualForm,liftIntegrand,dualSwap,indicator,h]
  rw [← integrable_indicator_iff hd,← integral_indicator hd,he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,← dualForm_eq a Y]
  change (∫ p, U (dualSwap p) ∂(base d).prod (volume.prod P)) = ∫ p, U p ∂testVolume d P
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]

theorem dual_window_zero (h : CellDomain ξ κ Z) (hk : Measurable κ) (hf : SpatialFinite κ)
    (hz : Measurable Z) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C))
    {Y : WhiteL2 d P} (hy : ∀ i, ⟪h.generator i,Y⟫ = 0)
    {D : Set (ST d)} (hd : MeasurableSet D) {n : ℕ}
    (hw : D ⊆ Ioc 0 (n:ℝ) ×ˢ Metric.closedBall 0 (n:ℝ)) :
    IntegrableOn (spatialDual P κ Z Y) D (base d) ∧
    (∫ z in D, spatialDual P κ Z Y z ∂base d) = 0 := by
  let _ := ξ.isProbability
  have hb : Plus P (spaceVolume d) κ ((Prod.fst ⁻¹' D).indicator Z) :=
    plus_box hk hf hz hC he (measurable_fst hd) measurableSet_closedBall
      Metric.isBounded_closedBall (T := n) (fun z h => ⟨(hw h).2,(hw h).1.2⟩)
  obtain ⟨hi,he'⟩ := spatialDual_local hd hb Y
  refine ⟨hi,he'.trans (inner_zero_span hy ?_)⟩
  let H : LevyIntegration.Field d Ω := deterministic (D.indicator (fun _ => 1))
  have hh : ξ.Predictable H := ξ.deterministic_predictable (measurable_const.indicator hd)
  have eq : H * Z = (Prod.fst ⁻¹' D).indicator Z := by
    ext1 z
    by_cases h : z.1 ∈ D <;> simp [H,deterministic,h,indicator,mem_preimage]
  have hi' : Plus P (spaceVolume d) κ (H * Z) := eq.symm ▸ hb
  have hu : hi'.vec = hb.vec := by
    apply Lp.ext
    exact hi'.memLp.coeFn_toLp.trans ((EventuallyEq.of_eq (congrArg (lift (spaceVolume d) κ)
      eq)).trans hb.memLp.coeFn_toLp.symm)
  rw [← hu]
  exact h.density hh hi'

theorem dual_zero (h : CellDomain ξ κ Z) (hk : Measurable κ) (hf : SpatialFinite κ)
    (hz : Measurable Z) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C))
    {Y : WhiteL2 d P} (hy : ∀ i, ⟪h.generator i,Y⟫ = 0) :
    ∀ᵐ s ∂dt, ∀ᵐ y ∂volume, sliceDual P κ (timeSlice Z s) (timeSlice Y s) y = 0 := by
  let D (n : ℕ) : Set (ST d) := Ioc 0 (n:ℝ) ×ˢ Metric.closedBall 0 (n:ℝ)
  have hm (n) : MeasurableSet (D n) := measurableSet_Ioc.prod measurableSet_closedBall
  have ha (n) : ∀ᵐ z ∂base d, z ∈ D n → spatialDual P κ Z Y z = 0 := by
    have hi := (dual_window_zero h hk hf hz hC he hy (hm n) (n := n) Subset.rfl).1
    apply (ae_restrict_iff' (hm n)).mp
    apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro E hE _
    rw [Measure.restrict_restrict hE]
    exact (dual_window_zero h hk hf hz hC he hy (hE.inter (hm n)) inter_subset_right).2
  have he' : ∀ᵐ z ∂base d, spatialDual P κ Z Y z = 0 := by
    filter_upwards [ae_all_iff.mpr ha,base_positive d] with z hz hpos
    obtain ⟨n,hn⟩ := exists_nat_ge (max z.1 ‖z.2‖)
    exact hz n ⟨⟨hpos,(le_max_left _ _).trans hn⟩,by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (le_max_right _ _).trans hn⟩
  exact Measure.ae_ae_of_ae_prod he'

end BJ2026
