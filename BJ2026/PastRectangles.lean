module

public import BJ2026.PathCounts
public import BJ2026.ConfigKernel

/-!
# Generation of the Poisson past on bounded windows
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

open MeasurableSpace

def pastRectangles (d : ℕ) : Set (Set (Mark d)) :=
  image2 (· ×ˢ ·) (image2 (· ×ˢ ·) (range Iic)
    {E : Set (Space d) | MeasurableSet E}) {U : Set ℝ | IsOpen U}

theorem pastRectangles_pi (d : ℕ) : IsPiSystem (pastRectangles d) :=
  (isPiSystem_Iic.prod isPiSystem_measurableSet).prod isPiSystem_isOpen

theorem pastRectangles_gen (d : ℕ) :
    (inferInstance : MeasurableSpace (Mark d)) = generateFrom (pastRectangles d) := by
  have ht : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
    refine ⟨fun n => Iic n,fun n => ⟨_,rfl⟩,eq_univ_of_forall fun z => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_ge z
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hu : IsCountablySpanning {U : Set ℝ | IsOpen U} :=
    ⟨fun _ => (univ : Set ℝ),fun _ => (isOpen_univ : IsOpen (univ : Set ℝ)),iUnion_const _⟩
  have h₁ : generateFrom (range (Iic : ℝ → Set ℝ)) = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iic ℝ).symm
  have h₂ : generateFrom {U : Set ℝ | IsOpen U} = (inferInstance : MeasurableSpace ℝ) := rfl
  exact (generateFrom_eq_prod
    (generateFrom_eq_prod h₁ generateFrom_measurableSet ht isCountablySpanning_measurableSet)
    h₂ (ht.prod isCountablySpanning_measurableSet) hu).symm

theorem localized_counts {A : Set (Mark d)}
    (ha : MeasurableSet A) (hf : ξ.intensity A ≠ ∞)
    (h₀ : EventuallyMeasurable (whitePast L t) (ae P) (fun ω => ξ.N ω A))
    (hc : ∀ B ∈ pastRectangles d, EventuallyMeasurable (whitePast L t) (ae P)
      (fun ω => ξ.N ω (B ∩ A))) {B : Set (Mark d)} (hb : MeasurableSet B) :
    EventuallyMeasurable (whitePast L t) (ae P) (fun ω => ξ.N ω (B ∩ A)) := by
  induction B,hb using induction_on_inter (pastRectangles_gen d) (pastRectangles_pi d) with
  | empty => simp; exact measurable_const.eventuallyMeasurable
  | basic C h => exact hc C h
  | compl C h ih =>
    have hm : EventuallyMeasurable (whitePast L t) (ae P)
        (fun ω => ξ.N ω A - ξ.N ω (C ∩ A)) := Measurable.sub h₀ ih
    apply hm.congr
    filter_upwards [count_finite_ae ξ ha hf] with ω hω
    have he : Cᶜ ∩ A = A \ (C ∩ A) := by ext; simp; tauto
    rw [he,measure_sdiff inter_subset_right (h.inter ha).nullMeasurableSet
      (ne_top_of_le_ne_top hω (measure_mono inter_subset_right))]
  | iUnion C hd hm ih =>
    rw [iUnion_inter]
    have hd' : Pairwise (fun i j => Disjoint (C i ∩ A) (C j ∩ A)) :=
      fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left
    simp_rw [measure_iUnion hd' (fun i => (hm i).inter ha)]
    let _ : MeasurableSpace Ω := eventuallyMeasurableSpace (whitePast L t) (ae P)
    exact Measurable.tsum ih

def NoiseSet.cut (D : NoiseSet d) {A : Set (Space d)} (ha : MeasurableSet A) : NoiseSet d :=
  ⟨A ∩ D.region,ha.inter D.meas,D.bound.subset inter_subset_right⟩

theorem BasisPaths.restrict_count (h : BasisPaths ξ L) (hw : ξ.White)
    (D : NoiseSet d) (t : ℝ≥0) (k : ℕ) {B : Set (Mark d)} (hb : MeasurableSet B) :
    EventuallyMeasurable (whitePast L t) (ae P)
      (fun ω => ξ.N ω (B ∩ D.markSlab t (activeMarks id k))) := by
  have ho : IsOpen (activeMarks (id : ℝ → ℝ) k) :=
    isOpen_lt continuous_const continuous_id.abs
  have hz : AwayZero (activeMarks (id : ℝ → ℝ) k) :=
    ⟨1/((k:ℝ)+1),by positivity,fun _ h => le_of_lt h⟩
  refine localized_counts (ξ := ξ) (D.markSlab_meas t ho.measurableSet) ((D.jumpBox ξ 0 k).finite 0 t)
    (h.open_count hw D le_rfl hz ho) ?_ hb
  rintro _ ⟨_,⟨_,⟨a,rfl⟩,E,hE,rfl⟩,V,hV,rfl⟩
  have htime : Iic a ∩ Ioc 0 (t:ℝ) = Ioc 0 ((min a.toNNReal t : ℝ≥0) : ℝ) := by
    ext z
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,NNReal.coe_min,Real.coe_toNNReal',le_min_iff,le_max_iff]
    grind
  have he : (Iic a ×ˢ E) ×ˢ V ∩ D.markSlab t (activeMarks id k) =
      (D.cut hE).markSlab (min a.toNNReal t) (V ∩ activeMarks id k) := by
    rw [NoiseSet.markSlab,NoiseSet.slab,prod_inter_prod,prod_inter_prod,htime]
    rfl
  rw [he]
  exact h.open_count hw _ (min_le_right _ _)
    ⟨1/((k:ℝ)+1),by positivity,fun _ hv => le_of_lt hv.2⟩ ((show IsOpen V from hV).inter ho)

end BJ2026
