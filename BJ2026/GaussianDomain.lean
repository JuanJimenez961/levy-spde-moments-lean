module

public import BJ2026.GaussianCells
public import BJ2026.Cells

/-!
# Predictable density on Gaussian space-time windows
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

open MeasurableSpace

namespace GaussianWhite
variable (w : GaussianWhite d P)

def rectangles : Set (Set (ST d × Ω)) :=
  {E | ∃ (s : ℝ≥0) (B : Set (ST d)) (A : Set Ω), MeasurableSet B ∧
    MeasurableSet[w.F s] A ∧ (∀ z ∈ B, 0 < z.1 → (s:ℝ) < z.1) ∧ E = B ×ˢ A}

theorem rectangles_inter : IsPiSystem w.rectangles := by
  rintro _ ⟨s,B,A,hB,hA,hs,rfl⟩ _ ⟨t,D,C,hD,hC,ht,rfl⟩ _
  refine ⟨max s t,B ∩ D,A ∩ C,hB.inter hD,
    (w.F.mono (le_max_left _ _) _ hA).inter (w.F.mono (le_max_right _ _) _ hC),
    fun z hz hp => max_lt (hs z hz.1 hp) (ht z hz.2 hp),prod_inter_prod⟩

theorem rectangles_le :
    generateFrom w.rectangles ≤ (inferInstance : MeasurableSpace (ST d × Ω)) := by
  apply generateFrom_le
  rintro _ ⟨s,B,A,hB,hA,_,rfl⟩
  exact hB.prod (w.F.le s _ hA)

theorem cells_sub : cells w.clock ⊆ w.rectangles := by
  rintro _ ⟨_,⟨_,hA,D,hD,rfl⟩,rfl⟩
  rcases hA with ⟨A,hA,rfl⟩ | ⟨a,b,A,hA,rfl⟩
  · refine ⟨0,{z | z.1.toNNReal = 0 ∧ z.2 ∈ D},A,
      (measurableSet_eq_fun (measurable_real_toNNReal.comp measurable_fst)
        measurable_const).inter (hD.1.preimage measurable_snd),hA,fun _ _ hp => hp,?_⟩
    ext q
    simp [predPoint,and_right_comm]
  refine ⟨a,{z | z.1.toNNReal ∈ Ioc a b ∧ z.2 ∈ D},A,
    (measurableSet_Ioc.preimage (measurable_real_toNNReal.comp measurable_fst)).inter
      (hD.1.preimage measurable_snd),hA,fun z hz _ =>
        Real.lt_toNNReal_iff_coe_lt.mp hz.1.1,?_⟩
  ext q
  simp [predPoint,and_right_comm]

theorem pred_rep (hp : w.clock.Predictable Z) :
    AEStronglyMeasurable[generateFrom w.rectangles] Z ((base d).prod P) := by
  let _ := w.probability
  obtain ⟨H,hH,he⟩ := cells_rep hp
  have hm : Measurable[generateFrom w.rectangles] H :=
    hH.mono (generateFrom_mono w.cells_sub) le_rfl
  exact hm.stronglyMeasurable.aestronglyMeasurable.congr
    ((Measure.quasiMeasurePreserving_fst.ae (base_positive d)).mono he)

def window (d : ℕ) (n : ℕ) :=
  spanningSets (base d) n ∩ {z : ST d | 0 < z.1}

theorem window_meas (d n : ℕ) : MeasurableSet (window d n) :=
  (measurableSet_spanningSets _ _).inter (measurableSet_lt measurable_const measurable_fst)

theorem window_finite (d n : ℕ) : base d (window d n) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_spanningSets_lt_top (base d) n).ne
    (measure_mono inter_subset_left)

theorem density {g : WhiteL2 d P} (hg : ∀ U : GaussianCell w, ⟪U.input,g⟫ = 0)
    {f : WhiteL2 d P} (hf : AEStronglyMeasurable[generateFrom w.rectangles] f
      ((base d).prod P)) : ⟪f,g⟫ = 0 := by
  let _ := w.probability
  have hu : univ ∈ w.rectangles :=
    ⟨0,univ,univ,MeasurableSet.univ,MeasurableSet.univ,fun _ _ h => h,by simp⟩
  refine l2_pi_test w.rectangles_le rfl w.rectangles_inter hu
    (W := fun n => window d n ×ˢ univ)
    (fun n => (window_meas d n).prod MeasurableSet.univ) (fun n => ?_)
    (fun i j hij z hz => ⟨⟨monotone_spanningSets _ hij hz.1.1,hz.1.2⟩,hz.2⟩) ?_ ?_ hf
  · rw [Measure.prod_prod,measure_univ,mul_one]
    exact window_finite d n
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (base_positive d)] with z hz
    exact ⟨_,⟨mem_spanningSetsIndex _ z.1,hz⟩,mem_univ _⟩
  · rintro j _ ⟨s,B,A,hb,ha,hs,rfl⟩
    let U : GaussianCell w := ⟨s,A,ha,B ∩ window d j,hb.inter (window_meas d j),
      ne_top_of_le_ne_top (window_finite d j) (measure_mono inter_subset_right),
      fun z hz => hs z hz.1 hz.2.2⟩
    have h := hg U
    rw [GaussianCell.input,L2.inner_indicatorConstLp_one] at h
    rw [prod_inter_prod,inter_univ]
    exact h

theorem mem_predictable (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P)) :
    hi.toLp Z ∈ w.predictableSpace :=
  closedSpan_test fun _ hg => w.density hg ((w.pred_rep hp).congr hi.coeFn_toLp.symm)

end GaussianWhite

end BJ2026
