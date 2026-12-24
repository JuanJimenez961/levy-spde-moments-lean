module

public import BJ2026.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Tempered functions and Schwartz tests

The definition uses the real exponent in Definition 2. For translations
we pass to the equivalent weights built from one plus the norm.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : Space d → E}

def tempered (f : Space d → E) :=
  Measurable f ∧ ∃ l : ℝ, 0 < l ∧
    Integrable (fun x => (1 + ‖x‖^2) ^ (-l) * ‖f x‖)

def wt (n : ℕ) (x : Space d) := (1 + ‖x‖)^n

theorem wt_continuous (n : ℕ) : Continuous (wt (d := d) n) := by
  unfold wt
  fun_prop

theorem wt_pos (n : ℕ) (x : Space d) : 0 < wt n x := by unfold wt; positivity

theorem wt_one (n : ℕ) (x : Space d) : 1 ≤ wt n x :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

theorem wt_sub (n : ℕ) (x y : Space d) : wt n (x-y) ≤ wt n x * wt n y := by
  rw [wt,wt,wt,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [norm_sub_le x y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]

omit [SecondCountableTopology E] in
theorem tempered.weight (h : tempered f) :
    ∃ n : ℕ, Integrable (fun x => ‖f x‖ / wt n x) := by
  obtain ⟨hm,l,hl,hi⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_ge l
  refine ⟨2*k,hi.mono' (hm.norm.div (wt_continuous _).measurable).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (wt_pos _ _).le),
    Real.rpow_neg (by positivity),mul_comm _ ‖f x‖,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (inv_le_inv₀ (wt_pos _ _) (by positivity)).mpr
  refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hk).trans ?_
  rw [Real.rpow_natCast,wt,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) _

theorem tempered.local (h : tempered f) : LocallyIntegrable f volume := by
  obtain ⟨n,hi⟩ := h.weight
  have he : (fun x => ‖f x‖ / wt n x * wt n x) = (fun x => ‖f x‖) :=
    funext fun x => div_mul_cancel₀ _ (wt_pos _ _).ne'
  have hl := hi.locallyIntegrable.mul_continuous (wt_continuous n)
  rw [he] at hl
  exact locallyIntegrable_iff.mpr fun K hk =>
    (hl.integrableOn_isCompact hk).mono' h.1.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)

theorem schwartz_weight (φ : 𝓢(Space d, ℂ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, wt n x * ‖φ x‖ ≤ C := by
  let C := 2 ^ n * (((Finset.Iic (n,0)).sup
    fun p => SchwartzMap.seminorm ℂ p.1 p.2) φ)
  have h (x) : wt n x * ‖φ x‖ ≤ C := by
    simpa only [wt,C,norm_iteratedFDeriv_zero] using
      (one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n,0)) (le_refl n) (le_refl 0) φ x)
  exact ⟨C,(mul_nonneg (wt_pos _ _).le (norm_nonneg _)).trans (h 0),h⟩

omit [SecondCountableTopology E] in
theorem tempered.test (h : tempered f) (φ : 𝓢(Space d, ℂ)) :
    Integrable (fun x => ‖f x‖ * ‖φ x‖) := by
  obtain ⟨n,hi⟩ := h.weight
  obtain ⟨C,_,hc⟩ := schwartz_weight φ n
  refine (hi.mul_const C).mono' (h.1.norm.mul φ.continuous.measurable.norm).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,le_div_iff₀ (wt_pos _ _)]
  rw [mul_assoc,mul_comm ‖φ x‖]
  exact mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)

theorem tempered.mul_test {f : Space d → ℂ} (h : tempered f) (φ : 𝓢(Space d, ℂ)) :
    Integrable (fun x => f x * φ x) :=
  (h.test φ).mono' (h.1.mul φ.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_mul _ _).le)

theorem tempered.ofReal {k : Space d → ℝ} (h : tempered k) :
    tempered (fun x => (k x : ℂ)) := by
  obtain ⟨hm,l,hl,hi⟩ := h
  exact ⟨Complex.continuous_ofReal.measurable.comp hm,l,hl,by simpa using hi⟩

end BJ2026
