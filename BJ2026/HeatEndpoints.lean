module

public import BJ2026.ExampleJ
public import BJ2026.RieszMixture

/-!
# Passage from the spatial bound to the time integral, including the two excluded heat endpoints
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {D : ST d → ℝ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β α a b c : ℝ} {C : ℝ≥0∞} {τ : Measure (Space d)}

theorem SpatialBound.integral (h : SpatialBound D p a) (hp : 0 < p) (ha : -1 < a*(p/2)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t →
      columnMoment D p t ≤ C * timePower (1+a*(p/2)) t := by
  obtain ⟨C,hC,h⟩ := h
  apply PowerEstimate.integral
  refine PowerEstimate.from_bound ha (ENNReal.rpow_ne_top_of_nonneg
    (by positivity : 0 ≤ p/2) hC) fun t ht => ?_
  rw [← columnJ_power D hp,← timePower_pow,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow (h t ht) (by positivity)

theorem heat_riesz_time_iff (ha : 0 < α) (hd : α < d) (ht : 0 < t) :
    (∫⁻ s, timePower (d*(1-p)/2 + α*p/4) s ∂during t) ≠ ∞ ↔
      p < (2*d+4)/(2*d-α) := by
  rw [timePower_interval_iff_at _ ht,heat_riesz_range ha hd]

theorem heat_bessel_time_iff (hd : 0 < d) (ht : 0 < t) :
    (∫⁻ s, timePower (d*(1-p)/2) s ∂during t) ≠ ∞ ↔ p < 1+2/d := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [timePower_interval_iff_at _ ht,add_comm (1:ℝ) (2/d),← sub_lt_iff_lt_add,
    lt_div_iff₀ h]
  constructor <;> intro hi <;> nlinarith

theorem heat_bessel_dimensions (hd : 0 < d) (ht : 0 < t) (hp : 2 ≤ p) :
    (∫⁻ s, timePower (d*(1-p)/2) s ∂during t) ≠ ∞ ↔ d = 1 ∧ p < 3 := by
  rw [heat_bessel_time_iff hd ht]
  have h : (0:ℝ) < d := by exact_mod_cast hd
  have e : p < 1+2/d → d = 1 := by
    intro he
    have h' := (one_lt_div h).mp (show 1 < 2/(d:ℝ) by linarith)
    have hd' : d < 2 := by exact_mod_cast h'
    omega
  constructor
  · intro he
    have h₁ := e he
    exact ⟨h₁,by rw [h₁] at he; norm_num at he; exact he⟩
  rintro ⟨rfl,hp'⟩
  norm_num
  exact hp'

theorem heat_riesz_endpoint (ha : 0 < α) (hd : α < d) (ht : 0 < t) :
    let p : ℝ := (2*d+4)/(2*d-α)
    d*(1-p)/2 + α*p/4 = -1 ∧
      (∫⁻ s, timePower (d*(1-p)/2 + α*p/4) s ∂during t) = ∞ := by
  dsimp only
  constructor
  · have hh : 0 < 2*d-α := by linarith
    linarith [div_mul_cancel₀ (2*(d:ℝ)+4) hh.ne']
  · exact not_not.mp (mt (heat_riesz_time_iff ha hd ht).mp (lt_irrefl _))

theorem heat_bessel_endpoint (hd : 0 < d) (ht : 0 < t) :
    let p : ℝ := 1+2/d
    d*(1-p)/2 = -1 ∧ (∫⁻ s, timePower (d*(1-p)/2) s ∂during t) = ∞ := by
  dsimp only
  constructor
  · have h : (0:ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  · exact not_not.mp (mt (heat_bessel_time_iff hd ht).mp (lt_irrefl _))

end BJ2026
