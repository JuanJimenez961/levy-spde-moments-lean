module

public import BJ2026.DerivativeCore
public import BJ2026.PicardProjection

/-!
# The Malliavin derivative on the finite Picard expansions of Theorem 7.3
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {G : Kernel ℝ (Space d)} [IsSFiniteKernel G]
    {κ : Space d → ℝ} {e : Equation} {X : ℕ → LevyIntegration.Field d Ω} {l : ℝ}

/-- Apply the derivative formula to the finite sum through order j.
The derivative kills the free term and shifts every other order down by one. -/
theorem Picard.derivative_truncation (h : Picard ξ G κ e X) (hw : ξ.White)
    (hf : PoissonFiltration ξ) (b : LinearData G κ) (hb : e.b = 0)
    (hl : ∀ r, e.σ r = l*r) (j : ℕ) (a : ST d) (hm : MemLp (pt (X j) a) 2 P) :
    MalliavinDomain ξ (hm.toLp _) ∧
    mallDerivative ξ (hm.toLp _) =
      ∑ n ∈ Finset.range j, (n+1:ℝ) •
        markedMultiple ξ n (sym (andersonKernel hw b e.η l (n+1) a)) := by
  have hz (n : ℕ) (hn : j < n) : scalarKernels ξ (hm.toLp _) n = 0 := by
    rw [scalarKernels,h.chaos_coefficient hw hf b hb hl j n a hm,ite_eq_right (not_le.mpr hn)]
  obtain ⟨hd,he⟩ := derivative_finite (h.scalar_mem hw hf b hb hl j a hm) hz
  refine ⟨hd,he.trans (Finset.sum_congr rfl ?_)⟩
  intro n hn
  rw [scalarKernels,h.chaos_coefficient hw hf b hb hl j (n+1) a hm,
    ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hn))]

end BJ2026
