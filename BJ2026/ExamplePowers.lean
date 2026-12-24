module

public import BJ2026.DensityEstimate

/-!
# Examples 9 to 14. Time powers and the strict ranges of the moment estimates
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

theorem riesz_range (ha : 0 < α) (hd : α < d) (hp : 2 ≤ p) :
    ∃ q, RieszRange d (α/2) p q := by
  have hd' := ha.trans hd
  have hp' : 0 < p := by linarith
  have he : 0 < p⁻¹ + α/2/d := by positivity
  have h₁ : p⁻¹ ≤ (2:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp
  have h₂ : α/2/d < (1:ℝ)/2 := (div_lt_iff₀ hd').mpr (by linarith)
  refine ⟨(p⁻¹+α/2/d)⁻¹,by exact_mod_cast hd',by positivity,?_,hp',?_⟩
  · exact (one_lt_inv₀ he).mpr (by linarith)
  · rw [inv_inv,add_sub_cancel_right]

theorem heat_riesz_range (ha : 0 < α) (hd : α < d) :
    -1 < d*(1-p)/2 + α*p/4 ↔ p < (2*d+4)/(2*d-α) := by
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < 2*d-α)]
  constructor <;> intro h <;> nlinarith

theorem heat_riesz_power (ha : 0 < α) (hd : α < d) (hp : 2 ≤ p)
    (hu : p < (2*d+4)/(2*d-α)) :
    PowerEstimate (kPower (heatG d) (riesz d (α/2)) p) (1+d*(1-p)/2+α*p/4) := by
  obtain ⟨q,r⟩ := riesz_range ha hd hp
  have hq := zero_lt_one.trans r.source
  have hp' := r.target.ne'
  have hd' := (ha.trans hd).ne'
  have e : d*(1-q)/2*q⁻¹*p = d*(1-p)/2 + α*p/4 := by
    calc
      _ = d*(q⁻¹-1)/2*p := by field_simp
      _ = _ := by
        rw [show q⁻¹ = p⁻¹+α/2/d by linarith [r.scale]]
        field_simp
        ring
  rw [add_assoc,← e]
  exact (heat_density d hq).riesz r (by rw [e]; exact (heat_riesz_range ha hd).mpr hu)

theorem heat_bessel_power (ha : 0 < α) (hp : 2 ≤ p) (hu : p < 3) :
    PowerEstimate (kPower (heatG 1) (bessel 1 (α/2)) p) ((3-p)/2) := by
  have e : (3-p)/2 = 1 + (↑(1:ℕ):ℝ)*(1-p)/2 := by push_cast; ring
  rw [e]
  exact (heat_density 1 (by linarith : 0 < p)).bessel (by positivity)
    (by linarith) (by push_cast; linarith)

theorem wave1_riesz_power (ha : 0 < α) (hd : α < 1) (hp : 2 ≤ p) :
    PowerEstimate (kPower waveG1 (riesz 1 (α/2)) p) (2+α*p/2) := by
  obtain ⟨q,r⟩ := riesz_range (d := 1) ha (by simpa using hd) hp
  have hp' := r.target.ne'
  have he : 1*q⁻¹*p = 1+α*p/2 := by
    have h := r.scale
    push_cast at h
    rw [show q⁻¹ = p⁻¹+α/2 by linarith]
    field_simp
  rw [show 2+α*p/2 = 1+(1+α*p/2) by ring,← he]
  exact (waveG1_density (zero_lt_one.trans r.source)).riesz r
    (by rw [he]; have := r.target; linarith [show 0 < α*p by positivity])

theorem wave2_riesz_power (ha : 0 < α) (hd : α < 2) (hp : 2 ≤ p)
    (hu : p < 4/(2-α)) :
    PowerEstimate (kPower waveG2 (riesz 2 (α/2)) p) (3+α*p/2-p) := by
  obtain ⟨q,r⟩ := riesz_range (d := 2) ha (by simpa using hd) hp
  have hp' := r.target
  have hq := zero_lt_one.trans r.source
  have h := r.scale
  push_cast at h
  have hu' := (lt_div_iff₀ (by linarith : 0 < 2-α)).mp hu
  have hq' : q < 2 := by
    apply (inv_lt_inv₀ (by norm_num : (0:ℝ)<2) hq).mp
    have h' : (2-α)/4 < p⁻¹ := by rw [← one_div,div_lt_div_iff₀ (by norm_num) hp']; nlinarith
    linarith
  have he : (2-q)*q⁻¹*p = 2+α*p/2-p := by
    calc
      _ = (2*q⁻¹-1)*p := by field_simp
      _ = _ := by
        rw [show q⁻¹ = p⁻¹+α/4 by linarith]
        field_simp
        ring
  rw [show 3+α*p/2-p = 1+(2+α*p/2-p) by ring,← he]
  exact (waveG2_density hq hq').riesz r (by rw [he]; nlinarith)

theorem wave1_bessel_power (ha : 0 < α) (hp : 2 ≤ p) :
    PowerEstimate (kPower waveG1 (bessel 1 α) p) 2 := by
  simpa only [one_add_one_eq_two] using
    (waveG1_density (by linarith : 0 < p)).bessel ha (by linarith) (by norm_num)

theorem heat_heat_power (d : ℕ) (ha : 0 < α) (hp : 2 ≤ p) :
    PowerEstimate (kPower (heatG d) (heat d α) p) 1 := by
  refine ⟨zero_lt_one,_,heat_power_finite d (by linarith : 0 < p) ha,fun t ht => ?_⟩
  simpa only [heatG_mass d ht,ENNReal.one_rpow,one_mul,sub_self,timePower,
    ENNReal.rpow_zero,mul_one] using
    kPower_mass (heatG d) (heat_continuous d α).measurable (by linarith : 1 ≤ p) t

theorem wave_heat_power [IsSFiniteKernel G] (hm : ∀ t, 0 < t → mass G t = ENNReal.ofReal t)
    (ha : 0 < α) (hp : 2 ≤ p) :
    PowerEstimate (kPower G (heat d α) p) (p+1) := by
  refine ⟨by linarith,_,heat_power_finite d (by linarith : 0 < p) ha,fun t ht => ?_⟩
  rw [add_sub_cancel_right,timePower,mul_comm]
  simpa only [hm t ht] using
    kPower_mass G (heat_continuous d α).measurable (by linarith : 1 ≤ p) t

end BJ2026
