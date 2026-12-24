module

public import BJ2026.SpectralCells

/-!
# The predictable measure on the time and sample coordinates
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap MeasurableSpace
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {D E : Set (Space d)}

/-- The measurable structure here is the predictable σ-field of ξ. -/
def PredSite (_ξ : Noise d P) := ℝ≥0 × Ω

instance predSiteMeasurable (ξ : Noise d P) : MeasurableSpace (PredSite ξ) := ξ.F.predictable

def predCells (ξ : Noise d P) : Set (Set (PredSite ξ)) := pastCells ξ.F

def predSelect (ξ : Noise d P) (w : ℝ × Ω) : PredSite ξ := (w.1.toNNReal,w.2)

theorem predSelect_meas (ξ : Noise d P) : Measurable (predSelect ξ) := by
  have h : ξ.F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
    rw [← pastCells_generate]
    refine generateFrom_le ?_
    rintro _ (⟨B,hb,rfl⟩|⟨s,t,B,hb,rfl⟩)
    · exact (measurableSet_singleton _).prod (ξ.F.le _ _ hb)
    exact measurableSet_Ioc.prod (ξ.F.le _ _ hb)
  exact ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd).mono le_rfl h

def predLaw (ξ : Noise d P) : Measure (PredSite ξ) := (dt.prod P).map (predSelect ξ)

theorem predSelect_preserving (ξ : Noise d P) : MeasurePreserving (predSelect ξ)
    (dt.prod P) (predLaw ξ) := ⟨predSelect_meas ξ,rfl⟩

theorem predLaw_finite (ξ : Noise d P) {A : Set (PredSite ξ)} (ha : A ∈ predCells ξ) :
    predLaw ξ A ≠ ∞ := by
  let _ := ξ.isProbability
  have hg : generateFrom (predCells ξ) = (inferInstance : MeasurableSpace (PredSite ξ)) :=
    pastCells_generate ξ.F
  have hm : MeasurableSet A := hg.le A (measurableSet_generateFrom ha)
  have ht : ∃ t : ℝ≥0, ∀ p ∈ A, (show ℝ≥0 × Ω from p).1 ≤ t := by
    rcases ha with ⟨B,hB,rfl⟩|⟨a,b,B,hB,rfl⟩
    · exact ⟨0,fun _ hp => (mem_singleton_iff.mp hp.1).le⟩
    exact ⟨b,fun _ hp => hp.1.2⟩
  obtain ⟨t,ht⟩ := ht
  rw [predLaw,Measure.map_apply (predSelect_meas ξ) hm]
  refine ne_top_of_le_ne_top (b := (dt.prod P) (Iic (t:ℝ) ×ˢ univ)) ?_ (measure_mono ?_)
  · rw [Measure.prod_prod,measure_univ,mul_one,dt,Measure.restrict_apply measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
    exact measure_Ioc_lt_top.ne
  · exact fun p hp => ⟨Real.toNNReal_le_iff_le_coe.mp (ht _ hp),mem_univ _⟩

theorem predBase (ξ : Noise d P) : FiniteCells (predLaw ξ) (predCells ξ) :=
  ⟨pastCells_pi ξ.F,pastCells_generate ξ.F,pastCells_span ξ.F,fun _ => predLaw_finite ξ⟩

instance predLaw_sigma (ξ : Noise d P) : SigmaFinite (predLaw ξ) := by
  obtain ⟨s,hs,hU⟩ := (predBase ξ).spans
  exact ⟨⟨⟨s,fun _ => trivial,fun n => ((predBase ξ).finite _ (hs n)).lt_top,hU⟩⟩⟩

def predCoordinates (ξ : Noise d P) (z : ST d × Ω) : PredSite ξ × Space d :=
  (predSelect ξ (z.1.1,z.2),z.1.2)

theorem predCoordinates_preserving (ξ : Noise d P) :
    MeasurePreserving (predCoordinates ξ) ((base d).prod P) ((predLaw ξ).prod volume) := by
  let _ := ξ.isProbability
  let vol := (volume : Measure (Space d))
  have h₁ := measurePreserving_prodAssoc dt vol P
  have h₂ := (MeasurePreserving.id dt).prod (Measure.measurePreserving_swap (μ := vol) (ν := P))
  have h₃ := (measurePreserving_prodAssoc dt P vol).symm _
  have h₄ := (predSelect_preserving ξ).prod (MeasurePreserving.id vol)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

abbrev PredCell (ξ : Noise d P) := SpecCell (predCells ξ) d

def physicalCell (i : PredCell ξ) : ↥(cells ξ) :=
  ⟨predCoordinates ξ ⁻¹' (i.1.val ×ˢ i.2.val),
    ⟨_,⟨_,i.1.property,_,i.2.property,rfl⟩,rfl⟩⟩

theorem physicalCell_surjective (ξ : Noise d P) :
    Function.Surjective (physicalCell (ξ := ξ)) := by
  rintro ⟨_,⟨_,⟨A,hA,D,hD,rfl⟩,rfl⟩⟩
  exact ⟨(⟨A,hA⟩,⟨D,hD⟩),rfl⟩

end BJ2026
