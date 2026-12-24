module

public import BJ2026.WalkUpper
public import BJ2026.WaveMajorant

/-!
# The symmetric form of the resolvent at unit frequency scale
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

def greenMeasure (d : ℕ) := (volume : Measure (Space d)).withDensity (greenWeight 1)

theorem greenWeight_pos (x : Space d) : 0 < greenWeight 1 x :=
  ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top

theorem greenWeight_le_one (x : Space d) : greenWeight 1 x ≤ 1 := by
  have he : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1 + angular x ^ 2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  exact (ENNReal.inv_le_inv.mpr he).trans_eq (by simp)

theorem greenWeight_finite (x : Space d) : greenWeight 1 x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (greenWeight_le_one x)

theorem greenMeasure_le (d : ℕ) : greenMeasure d ≤ volume := by
  refine Measure.le_iff.mpr (fun A hA => ?_)
  rw [greenMeasure,withDensity_apply _ hA]
  exact (lintegral_mono greenWeight_le_one).trans_eq (by simp)

instance (d : ℕ) : IsLocallyFiniteMeasure (greenMeasure d) :=
  ⟨fun x => ⟨ball x 1,ball_mem_nhds _ zero_lt_one,
    (greenMeasure_le d _).trans_lt measure_ball_lt_top⟩⟩

theorem green_integral (hf : Measurable F) :
    (∫⁻ x, F x ∂greenMeasure d) = ∫⁻ x, greenWeight 1 x * F x :=
  lintegral_withDensity_eq_lintegral_mul volume (greenWeight_meas _) hf

/-- Fix an exactly symmetric version. Translation of the exceptional set is harmless. -/
def evenDensity (h : Space d → ℂ) (x : Space d) :=
  max (symbolDensity h x) (symbolDensity h (-x))

theorem evenDensity_meas (hm : Measurable h) : Measurable (evenDensity h) :=
  (symbolDensity_meas hm).max ((symbolDensity_meas hm).comp measurable_neg)

theorem evenDensity_even (h : Space d → ℂ) : Function.Even (evenDensity h) := by
  intro x
  simp [evenDensity,max_comm]

theorem evenDensity_finite (h : Space d → ℂ) (x : Space d) : evenDensity h x ≠ ∞ := by
  unfold evenDensity symbolDensity
  exact (max_lt (ENNReal.rpow_lt_top_of_nonneg zero_lt_two.le eNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg zero_lt_two.le eNorm_ne_top)).ne

theorem SpectralPair.evenDensity (A : SpectralPair κ h) :
    BJ2026.evenDensity h =ᵐ[volume] symbolDensity h := by
  filter_upwards [A.hermitian] with u hu
  simp only [BJ2026.evenDensity,symbolDensity,hu,← ofReal_norm,RCLike.norm_conj,max_self]

def greenJump (h : Space d → ℂ) (x y : Space d) := evenDensity h (y-x)

theorem greenJump_meas (hm : Measurable h) : Measurable (Function.uncurry (greenJump h)) :=
  (evenDensity_meas hm).comp (measurable_snd.sub measurable_fst)

theorem greenJump_symm (h : Space d → ℂ) (x y : Space d) : greenJump h x y = greenJump h y x := by
  simpa only [greenJump,neg_sub] using evenDensity_even h (x-y)

def greenStep (h : Space d → ℂ) := walk (greenMeasure d) (greenJump h)

def rho (h : Space d → ℂ) := rayleigh (greenMeasure d) (greenJump h)

theorem greenStep_integral (hm : Measurable h) (hf : Measurable F) (x : Space d) :
    greenStep h F x =
    ∫⁻ u, greenWeight 1 (u+x) * evenDensity h u * F (u+x) := by
  have hg : Measurable (greenJump h x) := (evenDensity_meas hm).comp (measurable_id.sub_const _)
  rw [greenStep,walk,green_integral (show Measurable (fun y => greenJump h x y * F y)
    from hg.mul hf),← lintegral_add_right_eq_self _ x]
  simp only [greenJump,add_sub_cancel_right,mul_assoc]

theorem greenStep_spectral (A : SpectralPair κ h) (hf : Measurable F) (x : Space d) :
    greenStep h F x =
    ∫⁻ u, greenWeight 1 (u+x) * symbolDensity h u * F (u+x) := by
  rw [greenStep_integral A.symbol.1 hf]
  apply lintegral_congr_ae
  filter_upwards [A.evenDensity] with u hu
  rw [hu]

end BJ2026
