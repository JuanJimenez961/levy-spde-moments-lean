module

public import BJ2026.HomogeneousDistribution
public import BJ2026.RieszSpectrum
public import BJ2026.SmallBox

/-!
# Remark 1. The three spatial regimes of the fractional symbol
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {A : 𝓢'(Space d,ℂ)} {H₀ : ℝ}

/-- We choose the unit multiplier in angular frequency. The increment
normalization is then determined by the energy of the unit interval. -/
def fractionalH (H : ℝ) (x : Space 1) : ℂ := (angular x ^ (1/2-H) : ℝ)

theorem tempered_line_power (ha : -1 < a) :
    tempered (fun x : Space 1 => angular x ^ a) := by
  simp only [angular,Real.mul_rpow (by positivity : 0 ≤ 2*π) (norm_nonneg _)]
  by_cases h : a ≤ 0
  · exact tempered_radial one_pos (by simpa using ha) h _
  have hp := lt_of_not_ge h
  have hi : Integrable (fun x : Space 1 => (1+‖x‖^2)^(-(2:ℝ)/2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp [Space]
  have hm : Measurable (fun x : Space 1 => (2*π)^a * ‖x‖^a) :=
    measurable_const.mul (measurable_id.norm.pow_const _)
  refine ⟨hm,1+a/2,by positivity,(hi.mul_const ((2*π)^a)).mono' ?_ (ae_of_all _ fun x => ?_)⟩
  · exact (((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const _).mul
      hm.norm).aestronglyMeasurable
  dsimp only
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),mul_comm ((2*π)^a),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h' : ‖x‖^a ≤ (1+‖x‖^2)^(a/2) := by
    calc
      _ = (‖x‖^2)^(a/2) := by
        rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
        ring_nf
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity),show -(1+a/2)+a/2 = -(2:ℝ)/2 by ring]

theorem fractional_tempered (hh : H₀ < 1) : tempered (fractionalH H₀) :=
  (tempered_line_power (a := 1/2-H₀) (by linarith)).ofReal

theorem fractional_square (H : ℝ) (x : Space 1) :
    ‖fractionalH H x‖^2 = angular x ^ (1-2*H) := by
  rw [fractionalH,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (angular_nonneg _) _),
    ← Real.rpow_two,← Real.rpow_mul (angular_nonneg _),show (1/2-H)*2 = 1-2*H by ring]

theorem fractional_square_tempered (hh : H₀ < 1) :
    tempered (fun x => ‖fractionalH H₀ x‖^2) := by
  simp_rw [fractional_square]
  exact tempered_line_power (by linarith)

theorem fractional_hermitian (H : ℝ) (x : Space 1) :
    fractionalH H (-x) = conj (fractionalH H x) := by
  simp [fractionalH,angular]

theorem fractional_degree (hh : H₀ < 1) :
    DistDegree (𝓕⁻ (fractional_tempered hh).distribution) (H₀-3/2) := by
  rw [show H₀-3/2 = -(1/2-H₀)-((1:ℕ):ℝ) by push_cast; ring]
  refine (fractional_tempered hh).inverse_degree fun t ht => ae_of_all _ fun x => ?_
  rw [fractionalH,fractionalH,angular_dilate ht,Real.mul_rpow ht.le (angular_nonneg _),
    Complex.ofReal_mul]

theorem fractional_nonzero (hh : H₀ < 1) :
    𝓕⁻ (fractional_tempered hh).distribution ≠ 0 := by
  apply (fractional_tempered hh).inverse_nonzero
  intro h
  obtain ⟨x,hx,he⟩ := ((show ∀ᵐ x : Space 1, x ≠ 0 from ae_iff.mpr (by simp)).and h).exists
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (angular_pos hx) _).ne' he

theorem fractional_singular (hh : H₀ < 1) (h : H₀ ≤ 1/2) (g : Space 1 → ℂ) :
    ¬ LocalDistributionRep (𝓕⁻ (fractional_tempered hh).distribution) g :=
  fun e => fractional_nonzero hh
    ((fractional_degree hh).regular_zero (by push_cast; linarith) e)

theorem fractional_white :
    𝓕⁻ (fractional_tempered (by norm_num : (1:ℝ)/2 < 1)).distribution =
      TemperedDistribution.delta 0 := by
  apply tempered.inverse_one
  intro x
  simp [fractionalH]

theorem fractional_riesz (hl : 1/2 < H₀) (hh : H₀ < 1) :
    A1 (riesz 1 (H₀-1/2)) (fractionalH H₀) (riesz 1 (2*H₀-1)) := by
  have he : fractionalH H₀ = rieszH 1 (H₀-1/2) := by
    ext x
    simp [fractionalH,rieszH,rieszFactor,neg_sub]
  rw [he,show H₀-1/2 = (2*H₀-1)/2 by ring]
  exact riesz_A1 (by linarith) (by push_cast; linarith)

end BJ2026
