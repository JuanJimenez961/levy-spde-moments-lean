module

public import BJ2026.DalangRiesz
public import BJ2026.PlanarIntegral
public import BJ2026.SpectralRate
public import BJ2026.HeatSpectrum

/-!
# The exact parameter restrictions for the three covariance families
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

theorem heat_dalang (d : ℕ) (ha : 0 < α) : Dalang (heatH d (α/2)) := by
  refine ⟨(heatH_continuous _ _).measurable,
    ne_top_of_le_ne_top (heatH_energy d (half_pos ha)) ?_⟩
  exact lintegral_mono fun x => mul_le_of_le_one_left' (greenWeight_le_one x)

theorem bessel_spatial_dalang (d : ℕ) (ha : 0 < α) :
    spatialDalang (bessel d α) = besselE d (2+α) 0 := by
  rw [spatialDalang,← bessel_semigroup zero_lt_two ha]
  refine lintegral_congr_ae ?_
  filter_upwards [besselE_ae d zero_lt_two] with x hx
  rw [hx,sub_zero]

theorem bessel_dalang_iff (d : ℕ) (ha : 0 < α) :
    Dalang (besselH d (α/2)) ↔ max 0 ((d:ℝ)-2) < α := by
  rw [(bessel_A1 d ha).dalang_iff,bessel_spatial_dalang d ha,
    bessel_origin d (by positivity),max_lt_iff,and_iff_right ha]
  constructor <;> intro e <;> linarith

theorem radial_product (a b : ℝ) (hx : x ≠ 0) :
    radialPow d a x * radialPow d b x = radialPow d (a+b) x := by
  rw [radialPow,radialPow,radialPow,Real.rpow_add (norm_pos_iff.mpr hx),
    ENNReal.ofReal_mul (by positivity)]

theorem riesz_local_iff (ha : 0 < α) (hd : α < d) (a : ℝ) :
    nearOrigin (riesz d α) (radialPow d a) ≠ ∞ ↔ -a < α := by
  have hp : 0 < d := by exact_mod_cast ha.trans hd
  let _ : NeZero d := ⟨hp.ne'⟩
  have e : nearOrigin (riesz d α) (radialPow d a) =
      ‖rieszScale d α‖ₑ * (∫⁻ x in ball 0 1, radialPow d (a+(α-d)) x) := by
    rw [nearOrigin,← lintegral_const_mul' _ _ eNorm_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ x : Space d ∂volume, x ≠ 0 from
      ae_iff.mpr (by simp))] with x hx
    rw [riesz_norm,← radial_product _ _ hx,mul_left_comm]
  have hc := eNorm_ne_zero.mpr (rieszScale_pos ha hd).ne'
  rw [e,show ∀ q : ℝ≥0∞, ‖rieszScale d α‖ₑ * q ≠ ∞ ↔ q ≠ ∞ from
    fun q => ⟨fun h he => h (by rw [he,ENNReal.mul_top hc]),ENNReal.mul_ne_top eNorm_ne_top⟩,
    radial_lintegral,radial_integrable_iff hp zero_lt_one]
  constructor <;> intro e <;> linarith

theorem riesz_dalang_iff (ha : 0 < α) (hd : α < d) :
    Dalang (rieszH d (α/2)) ↔ max 0 ((d:ℝ)-2) < α := by
  rw [max_lt_iff,and_iff_right ha]
  refine ⟨fun hD => ?_,fun hu => riesz_dalang ha hd (by linarith)⟩
  by_cases he : (2:ℝ) < d
  · have hi := ((riesz_A1 ha hd).c.kernel.dalang_riesz he).mp
      ((riesz_A1 ha hd).dalang_iff.mp hD)
    exact by linarith [(riesz_local_iff ha hd _).mp hi]
  · linarith

end BJ2026
