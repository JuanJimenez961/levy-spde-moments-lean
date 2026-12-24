module

public import BJ2026.PlusProduct
public import BJ2026.CovarianceSets
public import LevyIntegration.Variance.Colored.Completion

/-!
# The continuous extension of multiplication by the random weight
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

theorem Plus.colorDomain (a : Plus P (spaceVolume d) κ H) (hh : ξ.Predictable H) :
    ξ.ColorDomain κ H :=
  ⟨a.kernel,hh,(a.dom hh).absolute,(a.dom hh).energy⟩

theorem Plus.vec_color (a : Plus P (spaceVolume d) κ H) (hh : ξ.Predictable H) :
    a.vec = (a.colorDomain hh).transformL2 :=
  Lp.ext (a.memLp.coeFn_toLp.trans (a.colorDomain hh).coe_transformL2.symm)

theorem weighted_cell_predictable (hz : ξ.Predictable Z) (hb : B ∈ cells ξ) :
    ξ.Predictable (B.indicator Z) := by
  have he : (B.indicator (fun _ => (1:ℝ))) * Z = B.indicator Z := by
    ext z
    by_cases h : z ∈ B <;> simp [h]
  rw [← he]
  exact predictable_product (cells_pred hb) hz

namespace CellDomain

variable (b : CellDomain ξ κ Z)

theorem generator_color (hz : ξ.Predictable Z) (i : ↥(cells ξ)) :
    b.generator i ∈ ξ.colorSpan κ := by
  rw [generator,(b _ i.property).vec_color (weighted_cell_predictable hz i.property)]
  exact ColorDomain.mem_colorSpan _

theorem color_le (hz : ξ.Predictable Z) : b.completion ≤ ξ.colorSpace κ := by
  apply Submodule.topologicalClosure_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact b.generator_color hz i

theorem ordinary_le (hz : ξ.Predictable Z) (hk : Measurable κ) (hf : SpatialFinite κ) :
    b.completion ≤ (ordinary_cells ξ hk hf).completion := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact coloredDensity hf (weighted_cell_predictable hz i.property) (b _ i.property)

/-- An element of the weighted completion is already represented by the
spatial convolution of its product with Z. -/
def multiply (hz : ξ.Predictable Z) : b.completion →L[ℝ] ξ.colorSpace κ :=
  b.completion.subtypeL.codRestrict (ξ.colorSpace κ) (fun v => b.color_le hz v.property)

theorem norm_multiply (hz : ξ.Predictable Z) (v : b.completion) :
    ‖b.multiply hz v‖ = ‖v‖ := rfl

def integral (hw : ξ.White) (hz : ξ.Predictable Z) : b.completion →L[ℝ] Lp ℝ 2 P :=
  (hw.coloredL2 κ).comp (b.multiply hz)

theorem integral_norm (hw : ξ.White) (hz : ξ.Predictable Z) (v : b.completion) :
    ‖b.integral hw hz v‖ = Real.sqrt ξ.variance.toReal * ‖v‖ :=
  hw.norm_coloredL2 (b.multiply hz v)

theorem isometry (hw : ξ.White) (hz : ξ.Predictable Z) (v : b.completion) :
    (∫ ω, (b.integral hw hz v ω)^2 ∂P) = ξ.variance.toReal * ‖v‖^2 := by
  have e := real_inner_self_eq_norm_sq (b.integral hw hz v)
  rw [L2.inner_def,b.integral_norm,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg] at e
  simpa only [Real.inner_apply,star_trivial,sq] using e

def ofPlus (hh : ξ.Predictable H) (a : Plus P (spaceVolume d) κ (H*Z)) : b.completion :=
  ⟨a.vec,b.density hh a⟩

theorem multiply_ofPlus (hz : ξ.Predictable Z) (hh : ξ.Predictable H)
    (a : Plus P (spaceVolume d) κ (H*Z)) :
    b.multiply hz (b.ofPlus hh a) = (a.colorDomain (predictable_product hh hz)).toColorSpace :=
  Subtype.ext (a.vec_color (predictable_product hh hz))

theorem integral_ofPlus (hw : ξ.White) (hz : ξ.Predictable Z) (hh : ξ.Predictable H)
    (a : Plus P (spaceVolume d) κ (H*Z)) :
    ξ.ColoredIntegral κ (H*Z) (b.integral hw hz (b.ofPlus hh a)) := by
  rw [integral,ContinuousLinearMap.comp_apply,b.multiply_ofPlus hz]
  exact hw.coloredL2_eq _

end CellDomain

end BJ2026
