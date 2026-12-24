module

public import BJ2026.Multipliers

/-!
# Choosing the positive Laplace parameter in the heat and wave cases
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

open scoped Topology

theorem upsilon_antitone (h : Space d → ℂ) (D : PositiveBox d) : Antitone (upsilon h D) := by
  intro p q hp
  apply lintegral_mono
  intro u
  exact mul_le_mul_left (ENNReal.inv_le_inv.mpr
    (ENNReal.ofReal_le_ofReal (add_le_add hp le_rfl))) _

theorem upsilon_zero (hh : Measurable h) (D : PositiveBox d) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ n, 0 ≤ q n) :
    Tendsto (fun n => upsilon h D (q n)) atTop (𝓝 (upsilon h D 0)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have hm (n : ℕ) : Measurable (fun u => greenWeight (q n) u * symbolDensity h u) :=
      (greenWeight_meas _).mul (symbolDensity_meas hh)
    refine le_trans (lintegral_mono fun u => ?_) (lintegral_liminf_le hm)
    have ht : Tendsto (fun n => greenWeight (q n) u) atTop (𝓝 (greenWeight 0 u)) :=
      (ENNReal.tendsto_ofReal (hq.add_const (angular u ^ 2))).inv
    have hf : symbolDensity h u ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
    exact (ENNReal.Tendsto.mul_const ht (Or.inr hf)).liminf_eq.ge
  · exact limsup_le_of_le (h := Eventually.of_forall fun n => upsilon_antitone h D (hp n))

def smallRate (n : ℕ) : ℝ := 1 / (n+1:ℝ)
theorem smallRate_pos (n : ℕ) : 0 < smallRate n := by unfold smallRate; positivity

theorem smallRate_zero : Tendsto smallRate atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem HeatSymbol.threshold (b : HeatSymbol G) (hh : Measurable h) (D : PositiveBox d)
    (hc : c ≠ ∞) (ha : 1 < c * upsilon h D 0) :
    ∃ β : ℝ, 0 < β ∧ 1 < c * boxIntegral G h D β := by
  have hs := ENNReal.Tendsto.const_mul
    (upsilon_zero hh D smallRate_zero (fun n => (smallRate_pos n).le)) (Or.inr hc)
  obtain ⟨n,hn⟩ := (hs.eventually (lt_mem_nhds ha)).exists
  exact ⟨smallRate n,smallRate_pos n,by rw [b.box h D (smallRate_pos n)]; exact hn⟩

theorem WaveSymbol.threshold (b : WaveSymbol G) (hh : Measurable h) (D : PositiveBox d)
    (hc : c ≠ 0) (ha : 0 < upsilon h D 0) :
    ∃ β : ℝ, 0 < β ∧ 1 < c * boxIntegral G h D β := by
  have hq : Tendsto (fun n => (smallRate n)^2 / 4) atTop (𝓝 0) := by
    simpa using (smallRate_zero.pow 2).div_const (4:ℝ)
  have hu := upsilon_zero hh D hq (fun _ => by positivity)
  have h₁ : Tendsto (fun n => (ENNReal.ofReal (2*smallRate n))⁻¹) atTop (𝓝 ∞) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,ENNReal.inv_zero] using
      (ENNReal.tendsto_ofReal (smallRate_zero.const_mul 2)).inv
  have h₂ := ENNReal.Tendsto.mul h₁ (Or.inl ENNReal.top_ne_zero) hu (Or.inl ha.ne')
  rw [ENNReal.top_mul ha.ne'] at h₂
  have h₃ := ENNReal.Tendsto.const_mul (a := c) h₂ (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top hc] at h₃
  obtain ⟨n,hn⟩ := (h₃.eventually (lt_mem_nhds ENNReal.one_lt_top)).exists
  exact ⟨smallRate n,smallRate_pos n,by rw [b.box h D (smallRate_pos n)]; exact hn⟩

/-- The two alternatives in the box condition. -/
def LowerCondition (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (c : ℝ≥0∞) :=
  ∃ D : PositiveBox d, (HeatSymbol G ∧ 1 < c * upsilon h D 0) ∨
    (WaveSymbol G ∧ 0 < upsilon h D 0)

theorem LowerCondition.rate (b : LowerCondition G h c) (hh : Measurable h)
    (hc : c ≠ ∞) (hp : c ≠ 0) :
    ∃ D : PositiveBox d, ∃ β : ℝ, 0 < β ∧ 1 < c * boxIntegral G h D β := by
  obtain ⟨D,hD⟩ := b
  exact ⟨D,hD.elim (fun e => e.1.threshold hh D hc e.2) fun e => e.1.threshold hh D hp e.2⟩

end BJ2026
