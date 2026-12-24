module

public import BJ2026.DensityJ
public import BJ2026.ExamplePowers

/-!
# Examples 10, 11, 13 and 14. The spatial exponents of the paper
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {D : ST d → ℝ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β α a b c : ℝ} {C : ℝ≥0∞} {τ : Measure (Space d)}

theorem heat_riesz_J (ha : 0 < α) (hd : α < d) (hp : 2 ≤ p) :
    SpatialBound (detProfile (heatG d) (riesz d (α/2))) p
      (d * (1/p + α/(2*d) - 1)) := by
  obtain ⟨q,r⟩ := riesz_range ha hd hp
  have hq := zero_lt_one.trans r.source
  have e : (d:ℝ)*(1-q)/2*(q/2)⁻¹ = d * (1/p + α/(2*d) - 1) := by
    calc
      _ = d * (q⁻¹-1) := by field_simp
      _ = _ := by rw [one_div,r.scale,div_div]; ring
  rw [← e]
  exact (heat_density d hq).riesz_J r

theorem heat_bessel_J (d : ℕ) (ha : 0 < α) (hp : 2 ≤ p) :
    SpatialBound (detProfile (heatG d) (bessel d (α/2))) p (d*(1-p)/p) := by
  rw [show (d:ℝ)*(1-p)/p = d*(1-p)/2*(p/2)⁻¹ by ring]
  exact (heat_density d (zero_lt_two.trans_le hp)).bessel_J (by positivity) (by linarith)

theorem wave1_riesz_J (ha : 0 < α) (hd : α < 1) (hp : 2 ≤ p) :
    SpatialBound (detProfile waveG1 (riesz 1 (α/2))) p (2/p + α) := by
  obtain ⟨q,r⟩ := riesz_range (d := 1) ha (by simpa using hd) hp
  have h := r.scale
  push_cast at h
  rw [show 2/p + α = 1*(q/2)⁻¹ by rw [div_eq_mul_inv,h]; ring]
  exact (waveG1_density (zero_lt_one.trans r.source)).riesz_J r

theorem wave2_riesz_J (ha : 0 < α) (hd : α < 2) (hp : 2 ≤ p)
    (hu : p < 4/(2-α)) :
    SpatialBound (detProfile waveG2 (riesz 2 (α/2))) p (4/p + α - 2) := by
  obtain ⟨q,r⟩ := riesz_range (d := 2) ha (by simpa using hd) hp
  have hq := zero_lt_one.trans r.source
  have hq' := (greenTwo_memLp_iff zero_lt_one hq).mp
    ((planar_riesz_source_iff zero_lt_one hd r).mpr hu)
  have h := r.scale
  push_cast at h
  have e : (2-q)*(q/2)⁻¹ = 4/p + α - 2 := by
    calc
      _ = 4*q⁻¹-2 := by field_simp; ring
      _ = _ := by rw [div_eq_mul_inv,h]; ring
  rw [← e]
  exact (waveG2_density hq hq').riesz_J r

theorem wave1_bessel_J (ha : 0 < α) (hp : 2 ≤ p) :
    SpatialBound (detProfile waveG1 (bessel 1 (α/2))) p (2/p) := by
  rw [show 2/p = 1*(p/2)⁻¹ by ring]
  exact (waveG1_density (zero_lt_two.trans_le hp)).bessel_J (by positivity) (by linarith)

end BJ2026
