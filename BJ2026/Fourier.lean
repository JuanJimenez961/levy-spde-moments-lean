module

public import Mathlib.Analysis.Fourier.LpSpace
public import LevyIntegration.Noise

/-!
# Fourier inversion in the square integrable class

Appendix A. Mathlib's unitary transform uses the frequency ξ/(2π) for the
paper's angular frequency ξ. The existence and uniqueness assertion is
invariant under this change of variable. The L² identities below use
unitary coordinates on both sides.
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform LevyIntegration
open scoped ComplexInnerProductSpace
noncomputable section
namespace BJ2026

abbrev L2Space (d : ℕ) := Lp (α := Space d) ℂ 2
variable {d : ℕ}

/-- Lemma A.1. The inverse transform gives the representative, including
the distributional identification and uniqueness in the quotient L². -/
theorem fourierL2OfDistrib (U : 𝓢'(Space d, ℂ)) (h : L2Space d)
    (hU : 𝓕 U = Lp.toTemperedDistribution h) :
    ∃! g : L2Space d, U = Lp.toTemperedDistribution g ∧ 𝓕 g = h := by
  refine ⟨𝓕⁻ h, ⟨?_, fourier_fourierInv_eq h⟩, ?_⟩
  · rw [← Lp.fourierInv_toTemperedDistribution_eq, ← hU, fourierInv_fourier_eq]
  · rintro g ⟨_, hg⟩
    rw [← hg, fourierInv_fourier_eq]

/-- The two-test form of Plancherel used in Section 2. -/
theorem fourierPair {g k h l : L2Space d} (hg : 𝓕 g = h) (hk : 𝓕 k = l) :
    ⟪g, k⟫ = ⟪h, l⟫ := by
  rw [← hg, ← hk, Lp.inner_fourier_eq]

end BJ2026
