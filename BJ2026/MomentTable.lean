module

public import BJ2026.ExamplePowers

/-!
# Examples 15 through 18. The two powers in each row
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

variable {α : ℝ}

structure MomentRow (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p A B : ℝ) : Prop where
  order : 2 ≤ p
  second : ∃ u, A = p/2*u ∧ PowerEstimate (kPower G κ 2) u
  power : PowerEstimate (kPower G κ p) B

theorem MomentRow.rates (r : MomentRow G κ p a b) : RateEstimate G κ p a b := by
  obtain ⟨u,rfl,h⟩ := r.second
  exact power_rates (zero_lt_two.trans_le r.order) h r.power

theorem MomentRow.linear (r : MomentRow G κ p a b) : LocMoment G κ 2 := by
  obtain ⟨_,_,h⟩ := r.second
  exact h.local

theorem MomentRow.data (r : MomentRow G κ p a b) (hk : Measurable κ) (he : Function.Even κ)
    (hg : ∀ T, (∫⁻ t, mass G t ∂during T) ≠ ∞) : KernelData G κ :=
  ⟨⟨hk,he,r.linear⟩,hg⟩

/-- Example 17, first row. -/
theorem heat_heat_row (d : ℕ) (ha : 0 < α) (hp : 2 ≤ p) :
    MomentRow (heatG d) (heat d (α/2)) p (p/2) 1 :=
  ⟨hp,⟨1,(mul_one _).symm,heat_heat_power _ (by positivity) le_rfl⟩,
    heat_heat_power _ (by positivity) hp⟩

theorem heat_riesz_row (ha : 0 < α) (hd : α < d) (hD : (d:ℝ)-2 < α) (hp : 2 ≤ p)
    (hu : p < (2*d+4)/(2*d-α)) :
    MomentRow (heatG d) (riesz d (α/2)) p
      (p/2*(1-(d-α)/2)) (1+d*(1-p)/2+α*p/4) := by
  refine ⟨hp,⟨_,?_,heat_riesz_power ha hd le_rfl
    ((heat_riesz_range ha hd).mp (by linarith))⟩,
    heat_riesz_power ha hd hp hu⟩
  ring

theorem heat_bessel_row (ha : 0 < α) (hp : 2 ≤ p) (hu : p < 3) :
    MomentRow (heatG 1) (bessel 1 (α/2)) p (p/4) ((3-p)/2) := by
  refine ⟨hp,⟨_,?_,heat_bessel_power ha le_rfl (by norm_num)⟩,
    heat_bessel_power ha hp hu⟩
  ring

/-- Example 18, first row. -/
theorem wave_heat_row [IsSFiniteKernel G] (hm : ∀ t, 0 < t → mass G t = ENNReal.ofReal t)
    (ha : 0 < α) (hp : 2 ≤ p) :
    MomentRow G (heat d (α/2)) p (3*p/2) (p+1) := by
  refine ⟨hp,⟨_,?_,wave_heat_power hm (by positivity) le_rfl⟩,
    wave_heat_power hm (by positivity) hp⟩
  ring

theorem wave1_riesz_row (ha : 0 < α) (hd : α < 1) (hp : 2 ≤ p) :
    MomentRow waveG1 (riesz 1 (α/2)) p (p*(α+2)/2) (2+α*p/2) := by
  refine ⟨hp,⟨_,?_,wave1_riesz_power ha hd le_rfl⟩,wave1_riesz_power ha hd hp⟩
  ring

theorem wave2_riesz_row (ha : 0 < α) (hd : α < 2) (hp : 2 ≤ p) (hu : p < 4/(2-α)) :
    MomentRow waveG2 (riesz 2 (α/2)) p (p*(α+1)/2) (3+α*p/2-p) := by
  refine ⟨hp,⟨_,?_,wave2_riesz_power ha hd le_rfl (hp.trans_lt hu)⟩,
    wave2_riesz_power ha hd hp hu⟩
  ring

theorem wave1_bessel_row (ha : 0 < α) (hp : 2 ≤ p) :
    MomentRow waveG1 (bessel 1 α) p p 2 := by
  refine ⟨hp,⟨_,?_,wave1_bessel_power ha le_rfl⟩,wave1_bessel_power ha hp⟩
  ring

theorem mass_window {m : ℝ → ℝ≥0∞} (hm : ∀ t, 0 < t → mass G t = m t)
    (h : Monotone m) (hf : ∀ t, m t ≠ ∞) (T : ℝ) : (∫⁻ t, mass G t ∂during T) ≠ ∞ := by
  have hi : (∫⁻ _ : ℝ, m T ∂during T) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (hf T) (measure_ne_top _ _)
  refine ne_top_of_le_ne_top hi (lintegral_mono_ae ?_)
  filter_upwards [during_mem T] with t ht
  rw [hm _ ht.1]
  exact h ht.2.le

theorem heat_drift (d : ℕ) (T : ℝ) : (∫⁻ t, mass (heatG d) t ∂during T) ≠ ∞ :=
  mass_window (m := fun _ => 1) (fun _ ht => heatG_mass _ ht) monotone_const
    (fun _ => ENNReal.one_ne_top) T

theorem wave_drift (hm : ∀ t, 0 < t → mass G t = ENNReal.ofReal t) (T : ℝ) :
    (∫⁻ t, mass G t ∂during T) ≠ ∞ :=
  mass_window hm ENNReal.ofReal_mono (fun _ => ENNReal.ofReal_ne_top) T

end BJ2026
