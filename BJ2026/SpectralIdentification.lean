module

public import BJ2026.PhysicalCells

/-!
# The spectral realization of the ordinary predictable completion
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

abbrev PredL2 (ξ : Noise d P) (h : Space d → ℂ) :=
  Lp ℂ 2 ((predLaw ξ).prod (spectralLaw h))

def spectralMap (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) :
    WhiteL2 d P →L[ℝ] PredL2 ξ h :=
  (cell_gram b B hn).realize

theorem spectralMap_elementary (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (i : PredCell ξ) :
    spectralMap b B hn (physicalVector b i) = specVector (predBase ξ) B hn i :=
  (cell_gram b B hn).realize_generator i

theorem spectralMap_norm (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) {X : WhiteL2 d P} (hx : X ∈ b.completion) :
    ‖spectralMap b B hn X‖ = ‖X‖ := by
  rw [← physicalVector_span] at hx
  simpa only [spectralMap,Real.sqrt_one,one_mul] using (cell_gram b B hn).realize_norm hx

/-- Equality and uniqueness are in the L² quotients. Points where the
spectral measure vanishes introduce no extra degrees of freedom. -/
theorem spectralMap_range (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (Y : PredL2 ξ h) :
    HermitianRep (predLaw ξ) (spectralLaw h) Y ↔
      ∃! X : WhiteL2 d P, X ∈ b.completion ∧ spectralMap b B hn X = Y := by
  rw [← spectral_span_iff (predBase ξ) B hn,← physicalVector_span]
  let G := cell_gram b B hn
  constructor
  · intro hy
    refine ⟨G.flip.realize Y,⟨G.flip.realize_mem _,G.realize_reverse hy⟩,?_⟩
    rintro X ⟨hx,rfl⟩
    exact (G.reverse_realize hx).symm
  · rintro ⟨X,⟨_,rfl⟩,_⟩
    exact G.realize_mem _

theorem spectral_field (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) {F : PredSite ξ × Space d → ℂ} (hm : Measurable F)
    (he : HermitianRep (predLaw ξ) (spectralLaw h) F)
    (hi : power2 ((predLaw ξ).prod (spectralLaw h)) F ≠ ∞) :
    ∃! X : WhiteL2 d P, X ∈ b.completion ∧
      ⇑(spectralMap b B hn X) =ᵐ[(predLaw ξ).prod (spectralLaw h)] F := by
  have := B.neg_spectral
  have hF := (power2_finite hm.aestronglyMeasurable).mp hi
  obtain ⟨X,⟨hx,hX⟩,hu⟩ := (spectralMap_range b B hn (hF.toLp _)).mp
    (he.congr hF.coeFn_toLp.symm)
  refine ⟨X,⟨hx,by rw [hX]; exact hF.coeFn_toLp⟩,fun V hv => hu V ?_⟩
  exact ⟨hv.1,Lp.ext (hv.2.trans hF.coeFn_toLp.symm)⟩

theorem spectralMap_energy (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) {X : WhiteL2 d P} (hx : X ∈ b.completion) :
    ξ.variance * power2 ((predLaw ξ).prod (spectralLaw h)) ⇑(spectralMap b B hn X) =
      ξ.variance * ‖X‖ₑ ^ (2:ℝ) := by
  rw [power2_eq (Lp.stronglyMeasurable _).aestronglyMeasurable,
    ← Lp.eNorm_def,← ofReal_norm,← ofReal_norm,spectralMap_norm b B hn hx]

end BJ2026
