module

public import BJ2026.DualLift
public import BJ2026.Predictable

/-!
# Elementary predictable cells and their exhaustion of positive time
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

open MeasurableSpace

theorem pastCells_pi (F : Filtration ℝ≥0 m) : IsPiSystem (pastCells F) := by
  rintro _ (⟨A,ha,rfl⟩|⟨a,b,A,ha,rfl⟩) _ (⟨B,hb,rfl⟩|⟨s,t,B,hb,rfl⟩) hn
  · rw [prod_inter_prod,inter_self]
    exact .inl ⟨_,ha.inter hb,rfl⟩
  · obtain ⟨p,hp,hq⟩ := hn
    exact absurd (show s < p.1 from hq.1.1)
      (not_lt.mpr ((mem_singleton_iff.mp hp.1).le.trans zero_le))
  · obtain ⟨p,hp,hq⟩ := hn
    exact absurd (show a < p.1 from hp.1.1)
      (not_lt.mpr ((mem_singleton_iff.mp hq.1).le.trans zero_le))
  · rw [prod_inter_prod,Ioc_inter_Ioc]
    exact .inr ⟨_,_,_,(F.mono (le_max_left _ _) _ ha).inter
      (F.mono (le_max_right _ _) _ hb),rfl⟩

theorem boundedBorel_pi (d : ℕ) : IsPiSystem (boundedBorel d) :=
  fun _ ha _ hb _ => ⟨ha.1.inter hb.1,ha.2.subset inter_subset_left⟩

def predPoint (q : ST d × Ω) : (ℝ≥0 × Ω) × Space d := ((q.1.1.toNNReal,q.2),q.1.2)

def cells (ξ : Noise d P) :=
  preimage (predPoint (d := d) (Ω := Ω)) ''
    image2 (· ×ˢ ·) (pastCells ξ.F) (boundedBorel d)

theorem cells_pi (ξ : Noise d P) : IsPiSystem (cells ξ) :=
  ((pastCells_pi ξ.F).prod (boundedBorel_pi d)).comap predPoint

theorem cells_gen (ξ : Noise d P) :
    generateFrom (cells ξ) = (ξ.F.predictable.prod (borel (Space d))).comap predPoint := by
  rw [← predictableProd,comap_generateFrom]
  rfl

theorem cells_meas (ξ : Noise d P) : generateFrom (cells ξ) ≤
    (inferInstance : MeasurableSpace (ST d × Ω)) := by
  refine generateFrom_le ?_
  rintro _ ⟨_,⟨A,hA,D,hD,rfl⟩,rfl⟩
  have hm : MeasurableSet A := by
    rcases hA with ⟨B,hb,rfl⟩|⟨s,t,B,hb,rfl⟩
    · exact (measurableSet_singleton _).prod (ξ.F.le _ _ hb)
    exact measurableSet_Ioc.prod (ξ.F.le _ _ hb)
  exact (hm.prod hD.1).preimage
    (((measurable_real_toNNReal.comp measurable_fst.fst).prodMk measurable_snd).prodMk
      measurable_fst.snd)

theorem cells_pred {D : Set (ST d × Ω)} (h : D ∈ cells ξ) :
    ξ.Predictable (D.indicator (fun _ => (1:ℝ))) := by
  refine ⟨measurable_const.indicator (cells_meas ξ _ (measurableSet_generateFrom h)),?_⟩
  obtain ⟨B,hb,rfl⟩ := h
  have hm : MeasurableSet[ξ.F.predictable.prod (borel (Space d))] B :=
    (predictableProd ξ.F d) ▸ measurableSet_generateFrom hb
  have he : (fun q : (ℝ≥0 × Ω) × Space d =>
      (predPoint ⁻¹' B).indicator (fun _ => (1:ℝ)) (((q.1.1:ℝ),q.2),q.1.2)) =
      B.indicator (fun _ => (1:ℝ)) := by
    ext1 q
    have hq : (((q.1.1:ℝ),q.2),q.1.2) ∈ predPoint ⁻¹' B ↔ q ∈ B := by
      rw [mem_preimage]
      simp [predPoint]
    by_cases hu : q ∈ B
    · rw [indicator_of_mem (hq.mpr hu),indicator_of_mem hu]
    rw [indicator_of_notMem (mt hq.mp hu),indicator_of_notMem hu]
  rw [he]
  exact measurable_const.indicator hm

def cellWindow (d : ℕ) (Ω : Type*) (n : ℕ) : Set (ST d × Ω) :=
  predPoint ⁻¹' ((Ioc 0 (n:ℝ≥0) ×ˢ univ) ×ˢ Metric.closedBall 0 n)

theorem cellWindow_mem (ξ : Noise d P) (n : ℕ) : cellWindow d Ω n ∈ cells ξ :=
  ⟨_,⟨_,Or.inr ⟨0,n,_,MeasurableSet.univ,rfl⟩,_,
    ⟨measurableSet_closedBall,Metric.isBounded_closedBall⟩,rfl⟩,rfl⟩

theorem cellWindow_mono (d : ℕ) (Ω : Type*) : Monotone (cellWindow d Ω) := by
  intro i j h p hp
  exact ⟨⟨⟨hp.1.1.1,hp.1.1.2.trans (Nat.cast_le.mpr h)⟩,hp.1.2⟩,
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h) hp.2⟩

theorem base_positive (d : ℕ) : ∀ᵐ p ∂base d, 0 < p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem cellWindow_cover (d : ℕ) (P : Measure Ω) [SFinite P] :
    ∀ᵐ q ∂(base d).prod P, ∃ n, q ∈ cellWindow d Ω n := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (base_positive d)] with q hq
  obtain ⟨n,hn⟩ := exists_nat_ge (max q.1.1 ‖q.1.2‖)
  refine ⟨n,⟨⟨Real.toNNReal_pos.mpr hq,?_⟩,mem_univ _⟩,?_⟩
  · change q.1.1.toNNReal ≤ n
    rw [Real.toNNReal_le_iff_le_coe,NNReal.coe_natCast]
    exact (le_max_left _ _).trans hn
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_max_right _ _).trans hn

theorem cells_rep (hp : ξ.Predictable H) :
    ∃ H' : LevyIntegration.Field d Ω, Measurable[generateFrom (cells ξ)] H' ∧
      ∀ z : ST d × Ω, 0 < z.1.1 → H' z = H z := by
  let H' := fun q : ST d × Ω => H (((q.1.1.toNNReal:ℝ),q.1.2),q.2)
  refine ⟨H',?_,fun q hq => by simp [H',max_eq_left hq.le]⟩
  rw [cells_gen]
  exact hp.predictable.comp (measurable_iff_comap_le.mpr (le_refl _)
    : @Measurable _ _ ((ξ.F.predictable.prod (borel (Space d))).comap predPoint)
      (ξ.F.predictable.prod (borel (Space d))) (predPoint (d := d) (Ω := Ω)))

end BJ2026
