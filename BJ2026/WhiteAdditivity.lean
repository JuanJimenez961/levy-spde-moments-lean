module

public import BJ2026.IndependentSeries
public import BJ2026.ComplexWhite

/-!
# Disjoint sets, independence and countable additivity of the centered Lévy basis
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {D E : Set (ST d)} {X Y : Ω → ℝ} {ι : Type*} {B : ι → Set (ST d)} {Z : ι → Ω → ℝ}

/-- An increment over a deterministic finite-volume Borel set. -/
structure BasisIncrement (ξ : Noise d P) (D : Set (ST d)) (X : Ω → ℝ) : Prop where
  meas : MeasurableSet D
  finite : base d D ≠ ∞
  value : ξ.BasisValue (Prod.fst ⁻¹' D) X

theorem increment_exists (ξ : Noise d P) (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    ∃ X, Measurable X ∧ BasisIncrement ξ D X := by
  have hs := ξ.simpleField_set hm hf
  obtain ⟨X,hX,h⟩ := integral_exists_measurable hs.1 hs.admissible
  exact ⟨hX.mk X,hX.measurable_mk,hm,hf,(basis_iff_integral hs).mpr
    ⟨h.1,h.2.congr_right hX.ae_eq_mk⟩⟩

theorem BasisIncrement.test (hx : BasisIncrement ξ D X) :
    WhiteTest ξ (D.indicator 1) X :=
  ⟨measurable_one.indicator hx.meas,
    memLp_indicator_const _ hx.meas.nullMeasurableSet 1 (Or.inr hx.finite),
    (basis_deterministic_iff hx.meas hx.finite).mp hx.value⟩

theorem BasisIncrement.mean (hx : BasisIncrement ξ D X) (hw : ξ.White) :
    (∫ ω, X ω ∂P) = 0 := hx.test.centered hw

theorem BasisIncrement.square (hx : BasisIncrement ξ D X) (hw : ξ.White) :
    MemLp X 2 P := hx.test.square hw

theorem BasisIncrement.cov (hx : BasisIncrement ξ D X) (hy : BasisIncrement ξ E Y) (hw : ξ.White) :
    (∫ ω, X ω * Y ω ∂P) = ξ.variance.toReal * (base d).real (D ∩ E) :=
  hw.basis_covariance hx.meas hy.meas hx.finite hy.finite hx.value hy.value

theorem increment_independence (hz : ∀ i, BasisIncrement ξ (B i) (Z i))
    (hd : Pairwise (Function.onFun Disjoint B)) : iIndepFun Z P :=
  BasisValue.iIndepFun (fun i => (hz i).value) (fun i => (hz i).meas) (fun i => (hz i).finite) hd

def BasisIncrement.vector (hx : BasisIncrement ξ D X) (hw : ξ.White) :=
  (hx.square hw).toLp _

theorem BasisIncrement.inner (hx : BasisIncrement ξ D X) (hy : BasisIncrement ξ E Y)
    (hw : ξ.White) :
    ⟪hx.vector hw,hy.vector hw⟫ = ξ.variance.toReal * (base d).real (D ∩ E) := by
  rw [vector,vector,inner_toLp,hx.cov hy hw]

theorem BasisIncrement.countably_additive [Countable ι] (hx : BasisIncrement ξ D X)
    (hw : ξ.White) (hz : ∀ i, BasisIncrement ξ (B i) (Z i))
    (hd : Pairwise (Function.onFun Disjoint B)) (he : (⋃ i, B i) = D) :
    HasSum (fun i => (hz i).vector hw) (hx.vector hw) := by
  have hsum {E : Set (ST d)} {Y : Ω → ℝ} (hy : BasisIncrement ξ E Y) :
      HasSum (fun i => ⟪(hz i).vector hw,hy.vector hw⟫) ⟪hx.vector hw,hy.vector hw⟫ := by
    simp_rw [BasisIncrement.inner]
    have hi : IntegrableOn (fun _ => (1:ℝ)) (⋃ i, B i ∩ E) (base d) := by
      rw [← iUnion_inter,he]
      exact integrableOn_const (ne_top_of_le_ne_top hx.finite (measure_mono inter_subset_left))
    have h := hasSum_integral_iUnion (fun i => (hz i).meas.inter hy.meas)
      (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left) hi
    rw [← iUnion_inter,he] at h
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using h.mul_left ξ.variance.toReal
  refine hasSum_nonneg_inner (fun i j => ?_) (fun j => hsum (hz j)) (hsum hx)
  rw [BasisIncrement.inner]
  exact mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg

theorem BasisIncrement.additive_ae {B : ℕ → Set (ST d)} {Z : ℕ → Ω → ℝ}
    (hx : BasisIncrement ξ D X) (hw : ξ.White) (hz : ∀ i, BasisIncrement ξ (B i) (Z i))
    (hd : Pairwise (Function.onFun Disjoint B)) (he : (⋃ i, B i) = D) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, Z i ω) atTop (𝓝 (X ω)) := by
  let _ := ξ.isProbability
  exact independent_L2_versions (increment_independence hz hd) (fun i => (hz i).square hw)
    (hx.square hw) (fun i => (hz i).mean hw) (hx.countably_additive hw hz hd he)

end BJ2026
