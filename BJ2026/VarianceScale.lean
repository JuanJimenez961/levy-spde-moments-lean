module

public import BJ2026.RandomBlock
public import BJ2026.DeterministicCriterion
public import BJ2026.Sufficiency

/-!
# Remark 4. The effect of the mark variance on the integrand spaces
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {κ : Space d → ℝ} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]
    {p q t T : ℝ} {I : Ω → ℝ}

variable {H Z : LevyIntegration.Field d Ω} {C : ℝ≥0∞} {u : ST d → ℝ}

variable {ξ' : Noise d P}

theorem variance_scale (hw : ξ.White) (hp : ξ.variance ≠ 0) (ξ' : Noise d P) (E : ℝ≥0∞) :
    ξ'.variance * E = ξ'.variance / ξ.variance * (ξ.variance * E) := by
  rw [← mul_assoc,ENNReal.div_mul_cancel hp hw.finite]

theorem variance_finite_iff (hw : ξ.White) (hp : ξ.variance ≠ 0) (E : ℝ≥0∞) :
    ξ.variance * E ≠ ∞ ↔ E ≠ ∞ := by
  refine ⟨fun h e => h ?_,ENNReal.mul_ne_top hw.finite⟩
  rw [e,ENNReal.mul_top hp]

theorem variance_null_iff (hp : ξ.variance ≠ 0) (E : ℝ≥0∞) :
    ξ.variance * E = 0 ↔ E = 0 := by
  simp only [mul_eq_zero,hp,false_or]

theorem weighted_rescaling (hw : ξ.White) (hp : ξ.variance ≠ 0) (ξ' : Noise d P)
    (κ : Space d → ℝ) (H Z : LevyIntegration.Field d Ω) :
    let E := fieldEnergy (lift (spaceVolume d) κ (H*Z)) P
    let A := plusEnergy P (spaceVolume d) κ (H*Z)
    ξ'.variance * E = ξ'.variance / ξ.variance * (ξ.variance * E) ∧
    ξ'.variance * A = ξ'.variance / ξ.variance * (ξ.variance * A) :=
  ⟨variance_scale hw hp _ _,variance_scale hw hp _ _⟩

theorem same_cells (hf : ξ.F = ξ'.F) : cells ξ = cells ξ' := by
  unfold cells
  rw [hf]

theorem same_cell_domain (hf : ξ.F = ξ'.F) :
    CellDomain ξ κ Z ↔ CellDomain ξ' κ Z := by
  unfold CellDomain
  rw [same_cells hf]

/-- Both closures are realized inside the same unscaled white L².
The generators and the closure are independent of the mark measure. -/
theorem same_completion (hf : ξ.F = ξ'.F) (h : CellDomain ξ κ Z) (h' : CellDomain ξ' κ Z) :
    h.completion = h'.completion := by
  have he : range h.generator = range h'.generator := by
    ext v
    constructor
    · rintro ⟨⟨B,hB⟩,rfl⟩
      exact ⟨⟨B,(same_cells hf) ▸ hB⟩,rfl⟩
    · rintro ⟨⟨B,hB⟩,rfl⟩
      exact ⟨⟨B,(same_cells hf).symm ▸ hB⟩,rfl⟩
  unfold CellDomain.completion closedSpan
  rw [he]

end BJ2026
