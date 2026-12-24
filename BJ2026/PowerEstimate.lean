module

public import BJ2026.Mellin
public import BJ2026.Upper

/-!
# Power bounds and the two exponents in Examples 17 and 18
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

/-- The parameter a is the exponent after integration in time. -/
structure PowerEstimate (F : ℝ → ℝ≥0∞) (a : ℝ) : Prop where
  pos : 0 < a
  bound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t → F t ≤ C * timePower (a-1) t

theorem PowerEstimate.from_bound (ha : -1 < a) (hc : C ≠ ∞)
    (h : ∀ t, 0 < t → F t ≤ C * timePower a t) :
    PowerEstimate F (1+a) :=
  ⟨by linarith,C,hc,by simpa only [add_sub_cancel_left] using h⟩

theorem PowerEstimate.integral (h : PowerEstimate F a) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ t, 0 < t → (∫⁻ s, F s ∂during t) ≤ B * timePower a t := by
  obtain ⟨C,hC,hc⟩ := h.bound
  have ha := h.pos
  refine ⟨C * (ENNReal.ofReal a)⁻¹,ENNReal.mul_ne_top hC
    (ENNReal.inv_ne_top.mpr (by positivity)),fun t ht => ?_⟩
  rw [mul_assoc,← timePower_integral ha ht,← lintegral_const_mul' _ _ hC]
  exact lintegral_mono_ae ((during_mem t).mono fun _ hs => hc _ hs.1)

theorem PowerEstimate.local (h : PowerEstimate (kPower G κ p) a) : LocMoment G κ p := by
  intro t ht
  obtain ⟨B,hB,hb⟩ := h.integral
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (timePower_finite _ ht)) (hb _ ht)

theorem PowerEstimate.laplace_bound (h : PowerEstimate F a) (hc : 0 < c) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ β, 0 < β →
      laplace dt (c*β) F ≤ B * timePower (-a) β := by
  have ha := h.pos
  obtain ⟨C,hC,h⟩ := h.bound
  refine ⟨C * (ENNReal.ofReal (Real.Gamma a) * timePower (-a) c),ENNReal.mul_ne_top hC
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (timePower_finite _ hc)),fun β hβ => ?_⟩
  calc
    _ ≤ C * laplace dt (c*β) (timePower (a-1)) := by
      rw [laplace,laplace,← lintegral_const_mul' _ _ hC]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [mul_left_comm C]
      exact mul_le_mul_right (h t ht) _
    _ = _ := by
      rw [gamma_laplace ha (by positivity),timePower_scale _ hc hβ]
      ring

/-- One constant for both terms. Its independence of time or rate is
expressed by the order of the quantifiers. -/
def TwoPowers (F : ℝ → ℝ≥0∞) (a b : ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t → F t ≤ C * (timePower a t + timePower b t)

theorem TwoPowers.finite (h : TwoPowers F a b) (ht : 0 < t) : F t ≠ ∞ := by
  obtain ⟨C,hC,h⟩ := h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC
    (ENNReal.add_ne_top.mpr ⟨timePower_finite _ ht,timePower_finite _ ht⟩)) (h t ht)

theorem twoPowers_of_le {H J : ℝ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hC : C ≠ ∞) (hA : A ≠ ∞) (hB : B ≠ ∞) (hp : 0 < p)
    (h : ∀ t, 0 < t → F t ≤ C * (H t ^ p + J t))
    (h₁ : ∀ t, 0 < t → H t ≤ A * timePower a t)
    (h₂ : ∀ t, 0 < t → J t ≤ B * timePower b t) :
    TwoPowers F (p*a) b := by
  refine ⟨C * (A^p+B),ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg hp.le hA,hB⟩),fun t ht => ?_⟩
  rw [mul_assoc,mul_add (A^p+B)]
  refine (h t ht).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
  · refine (ENNReal.rpow_le_rpow (h₁ t ht) hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,timePower_pow,mul_comm a p]
    exact mul_le_mul_left le_self_add _
  · exact (h₂ t ht).trans (mul_le_mul_left le_add_self _)

/-- A and B are the positive exponents of inverse powers of β. -/
structure RateEstimate (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p A B : ℝ) : Prop where
  first : 0 < A
  second : 0 < B
  bound : TwoPowers (youngCost G κ p dt) (-A) (-B)

theorem RateEstimate.admissible (h : RateEstimate G κ p a b) :
    ∃ β, youngCost G κ p dt β ≠ ∞ := ⟨1,h.bound.finite zero_lt_one⟩

theorem power_rates (hp : 0 < p)
    (h₂ : PowerEstimate (kPower G κ 2) a) (h : PowerEstimate (kPower G κ p) b) :
    RateEstimate G κ p (p/2*a) b := by
  obtain ⟨A,hA,ha⟩ := h₂.laplace_bound (show (0:ℝ)<2 by norm_num)
  obtain ⟨B,hB,hb⟩ := h.laplace_bound hp
  refine ⟨mul_pos (by positivity) h₂.pos,h.pos,?_⟩
  have H := twoPowers_of_le (F := youngCost G κ p dt)
    (H := fun β => laplace dt (2*β) (kPower G κ 2))
    (J := fun β => laplace dt (p*β) (kPower G κ p)) ENNReal.one_ne_top hA hB
    (show 0 < p/2 by positivity) (fun _ _ => by rw [one_mul]; exact le_rfl) ha hb
  rwa [mul_neg] at H

end BJ2026
