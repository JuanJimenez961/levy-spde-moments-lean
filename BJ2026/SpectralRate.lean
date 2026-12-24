module

public import BJ2026.SeriesLimit
public import BJ2026.ExamplePowers

/-!
# Heat and wave exponents in terms of the symmetric quadratic form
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

inductive Dynamics where
  | heat
  | wave

def Dynamics.symbol (G : Kernel ℝ (Space d)) : Dynamics → Prop
  | .heat => HeatSymbol G
  | .wave => WaveSymbol G

def Dynamics.spectralRate (a q R : ℝ) : Dynamics → ℝ
  | .heat => (q*R)^(2/(2-a))
  | .wave => ((2:ℝ)^(1-a)*q*R)^(1/(3-a))

theorem critical_heat (ha : a < 2) (c R : ℝ≥0∞) :
    criticalRate (1-a/2) 1 1 c R = Dynamics.heat.spectralRate a c.toReal R.toReal := by
  rw [criticalRate,one_mul,mul_one,ENNReal.toReal_mul,Dynamics.spectralRate,
    show 1/(1-a/2) = 2/(2-a) from by
      have h₁ : 0 < 1-a/2 := by linarith
      have h₂ : 0 < 2-a := by linarith
      field_simp]

theorem critical_wave (ha : a < 2) (c R : ℝ≥0∞) :
    criticalRate (3-a) 2 (ENNReal.ofReal (1/4)) c R =
      Dynamics.wave.spectralRate a c.toReal R.toReal := by
  have hp : 0 < 3-a := by linarith
  have he : (2:ℝ) = ((2:ℝ)^(3-a))^(1/(3-a)) := by
    rw [← Real.rpow_mul (by norm_num),one_div,mul_inv_cancel₀ hp.ne',Real.rpow_one]
  have h₀ : (2:ℝ)^(3-a) = (2:ℝ)^(1-a)*4 := by
    rw [show 3-a = 1-a+2 by ring,Real.rpow_add (by norm_num),Real.rpow_two]
    norm_num
  rw [criticalRate,Dynamics.spectralRate,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)]
  conv_lhs => lhs; rw [he]
  rw [← Real.mul_rpow (by positivity) (by positivity),h₀]
  congr 1
  ring

theorem series_spectral_limit [IsSFiniteKernel G] {L : Dynamics} (hg : L.symbol G)
    (hd : 0 < d) (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (D : Dalang h)
    (H : HomogeneousSpectrum h a) (ha : a < 2) (hC : 0 < C) (hC' : C ≠ ∞) (hc : c ≠ ∞) :
    Tendsto (scaledLog (momentSeries G h C c)) atTop
      (𝓝 (L.spectralRate a c.toReal (rho h).toReal : EReal)) := by
  cases L with
  | heat =>
    rw [← critical_heat ha]
    exact (HeatSymbol.normalized hg H ha).limit hd A hn D H hC hC' hc
  | wave =>
    rw [← critical_wave ha]
    exact (WaveSymbol.normalized hg H ha).limit hd A hn D H hC hC' hc

theorem dalang_of_heat (hd : 0 < d) (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x)
    (he : PowerEstimate (kPower (heatG d) κ 2) a) : Dalang h := by
  obtain ⟨B,hB,hb⟩ := he.laplace_bound zero_lt_one
  have hi := ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (timePower_finite _ zero_lt_one))
    (hb 1 zero_lt_one)
  rw [one_mul] at hi
  have ht := spectralPower_laplace (heatG d) A.symbol.1 1
  simp_rw [(heatG_symbol d).laplace zero_lt_one] at ht
  refine ⟨A.symbol.1,ht.symm.trans_ne (Eq.trans_ne ?_ hi)⟩
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
  rw [kPower_spectral (heatG_rapid hd _ ht) A hn]

theorem riesz_dalang (ha : 0 < α) (hd : α < d) (hu : (d:ℝ)-α < 2) :
    Dalang (rieszH d (α/2)) :=
  dalang_of_heat (by exact_mod_cast ha.trans hd) (riesz_A1 ha hd).a
    (riesz_nonneg (by positivity) (by linarith))
    (heat_riesz_power ha hd le_rfl ((heat_riesz_range ha hd).mp (by linarith)))

theorem riesz_density (d : ℕ) (α : ℝ) (x : Space d) :
    symbolDensity (rieszH d (α/2)) x = ENNReal.ofReal ((angular x)^(-α)) := by
  rw [symbolDensity,← ofReal_norm,ENNReal.rpow_two,← ENNReal.ofReal_pow (norm_nonneg _),
    rieszH_sq]
  rfl

theorem riesz_homogeneous (ha : 0 < α) (hd : α < d) :
    HomogeneousSpectrum (rieszH d (α/2)) (d-α) := by
  refine ⟨(riesz_A1 ha hd).a.symbol.1,fun t ht => ae_of_all _ fun x => ?_⟩
  rw [riesz_density,riesz_density,angular_dilate ht,Real.mul_rpow ht.le (angular_nonneg _),
    ENNReal.ofReal_mul (by positivity),timePower,ENNReal.ofReal_rpow_of_pos ht,
    show (d:ℝ)-α-d = -α by ring]

end BJ2026
