module

public import BJ2026.Stopping
public import BJ2026.OneAtom

/-!
# Deterministic windows and their increments

A box has finite spatial and mark measures. The time length of a cell
controls its intensity, the compensator and the increase of the clock.
-/

@[expose] public section
open MeasureTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {K : ℝ}

/-- Deterministic cutoffs for the marked Poisson integral. -/
structure Box (ξ : Noise d P) where
  T : ℕ
  D : Set (Space d)
  J : Set ℝ
  space : MeasurableSet D
  marks : MeasurableSet J
  spaceFin : volume D ≠ ∞
  marksFin : ξ.ν J ≠ ∞

namespace Box
variable (B : Box ξ) {s t : ℝ≥0}

def cell (s t : ℝ≥0) := (Ioc (s:ℝ) (t:ℝ) ×ˢ B.D) ×ˢ B.J

def all := B.cell 0 B.T

def rate := volume.real B.D * ξ.ν.real B.J

theorem rate_nonneg : 0 ≤ B.rate := mul_nonneg measureReal_nonneg measureReal_nonneg

theorem measurable (s t : ℝ≥0) : MeasurableSet (B.cell s t) :=
  (measurableSet_Ioc.prod B.space).prod B.marks

theorem intensity_cell (s t : ℝ≥0) :
    ξ.intensity (B.cell s t) = ENNReal.ofReal ((t:ℝ) - s) * volume B.D * ξ.ν B.J := by
  let _ := ξ.sigmaFinite
  rw [cell,intensity,Measure.prod_prod,base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (s:ℝ) (t:ℝ) ⊆ Ioi (0:ℝ) from fun _ ha =>
      s.coe_nonneg.trans_lt ha.1),Real.volume_Ioc]

theorem finite (s t : ℝ≥0) : ξ.intensity (B.cell s t) ≠ ∞ := by
  rw [B.intensity_cell]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top B.spaceFin) B.marksFin

theorem real_cell (hst : s ≤ t) :
    ξ.intensity.real (B.cell s t) = ((t:ℝ) - s) * B.rate := by
  rw [measureReal_def,B.intensity_cell, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (s:ℝ) ≤ (t:ℝ) from hst)),mul_assoc]
  rfl

theorem diff_cell (s t : ℝ≥0) : B.cell 0 t \ B.cell 0 s = B.cell s t := by
  ext z
  simp only [cell,Set.mem_sdiff,mem_prod,mem_Ioc,NNReal.coe_zero]
  have := s.coe_nonneg
  grind

theorem cell_mono (hst : s ≤ t) : B.cell 0 s ⊆ B.cell 0 t :=
  fun _ h => ⟨⟨⟨h.1.1.1,h.1.1.2.trans (show (s:ℝ) ≤ (t:ℝ) from hst)⟩,h.1.2⟩,h.2⟩

theorem increment {g : Mark d → ℝ} {μ : Measure (Mark d)}
    (hg : Integrable g μ) (hsupp : ∀ a ∉ B.all, g a = 0) (hst : s ≤ t) :
    (∫ a, (slab d 0 t).indicator g a ∂μ) - (∫ a, (slab d 0 s).indicator g a ∂μ) =
      ∫ a in B.cell s t, g a ∂μ := by
  have he (r : ℝ≥0) : (slab d 0 r).indicator g = (B.cell 0 r).indicator g := by
    funext a
    by_cases ha : a ∈ B.all
    · by_cases hq : 0 < a.1.1 ∧ a.1.1 ≤ (r:ℝ) <;> simp [slab,cell,indicator,ha.1.2,ha.2,hq]
    · simp [indicator,hsupp a ha]
  rw [he,he,integral_indicator (B.measurable _ _),integral_indicator (B.measurable _ _),
    ← setIntegral_sdiff (B.measurable _ _) hg.integrableOn (B.cell_mono hst),B.diff_cell]

end Box

namespace BoundedMark
variable {B : Box ξ} {s t : ℝ≥0} (h : BoundedMark ξ R B.all K)
include h

theorem cut_terminal : atTime R B.T = R := by
  funext ω a
  by_cases ha : a ∈ B.all
  · exact indicator_of_mem (show a ∈ slab d 0 B.T from ha.1.1) _
  · simp [atTime,indicator,h.support ω a ha]

theorem clock_step (ω : Ω) (hst : s ≤ t) :
    clock ξ (atTime R t) ω ≤ clock ξ (atTime R s) ω +
      K^2 * (((t:ℝ) - s) * B.rate) := by
  have e := B.increment (h.path_square ω) (fun a ha => by simp [h.support ω a ha]) hst
  have he (u : ℝ≥0) : clock ξ (atTime R u) ω =
      ∫ a, (slab d 0 u).indicator (fun z => R ω z ^ 2) a ∂ξ.intensity := by
    apply integral_congr_ae
    filter_upwards with a
    by_cases ha : a ∈ slab d 0 u <;> simp [atTime,ha]
  rw [he,he,add_comm,← sub_le_iff_le_add,e,← B.real_cell hst]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (B.finite _ _))
  intro a _
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.bound ω a) _

theorem sample_step (ω : Ω) (hi : Integrable (R ω) (ξ.N ω)) (hst : s ≤ t) :
    ξ.centered (atTime R t) ω - ξ.centered (atTime R s) ω =
      (∫ a in B.cell s t, R ω a ∂ξ.N ω) - ∫ a in B.cell s t, R ω a ∂ξ.intensity := by
  unfold centered atTime
  rw [sub_sub_sub_comm, B.increment hi (h.support ω) hst,
    B.increment (h.path_integrable _) (h.support ω) hst]

theorem drift_bound (ω : Ω) (hst : s ≤ t) :
    |∫ a in B.cell s t, R ω a ∂ξ.intensity| ≤ K * (((t:ℝ) - s) * B.rate) := by
  rw [← B.real_cell hst,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (B.finite _ _))
  intro a _
  exact h.bound ω a

end BoundedMark
end BJ2026
