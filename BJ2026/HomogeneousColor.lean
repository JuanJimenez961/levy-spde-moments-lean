module

public import BJ2026.FourierDilation

/-!
# Homogeneity of the covariance, its spectral density and the spatial square root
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

/-- Degree −a, with the exceptional null set allowed to depend on the dilation. -/
def SpatialHomogeneity (f : Space d → ℝ) (a : ℝ) :=
  ∀ t, 0 < t → ∀ᵐ x ∂volume, f (t • x) = t^(-a) * f x

theorem spectral_scale_iff (ht : 0 < t) (a : ℝ) (d : ℕ) (z y : ℂ) :
    (↑(t^d : ℝ))⁻¹ * z = (↑(t^(-a) : ℝ)) * y ↔
      z = (↑((t⁻¹)^(a-(d:ℝ)) : ℝ)) * y := by
  have hp : (↑(t^d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero d ht.ne'
  rw [← mul_right_inj' hp,mul_inv_cancel_left₀ hp,← mul_assoc,← Complex.ofReal_mul,
    Real.inv_rpow ht.le,← Real.rpow_neg ht.le,neg_sub,
    Real.rpow_sub ht,Real.rpow_natCast,Real.rpow_neg ht.le,div_eq_mul_inv]

theorem SpectralPair.scale_iff (A : SpectralPair f h) (a : ℝ) :
    SpatialHomogeneity f a ↔
      ∀ t, 0 < t → ∀ᵐ x ∂volume, h (t • x) = (↑(t^(a-d) : ℝ)) * h x := by
  have h₀ (t : ℝ) (ht : 0 < t) :
      (∀ᵐ x ∂volume, f (t • x) = t^(-a) * f x) ↔
      (∀ᵐ x ∂volume, h (t⁻¹ • x) = (↑((t⁻¹)^(a-d) : ℝ)) * h x) := by
    have hd := A.eq.dilate ht
    have hm := A.eq.mul (↑(t^(-a) : ℝ))
    constructor
    · intro h₁
      have hr := hd.unique_right hm (h₁.mono fun x he => by simp only [he,Complex.ofReal_mul])
      filter_upwards [hr] with x hx
      exact (spectral_scale_iff ht a d _ _).mp hx
    · intro h₁
      have hl := hd.unique_left hm (h₁.mono fun x he => (spectral_scale_iff ht a d _ _).mpr he)
      filter_upwards [hl] with x hx
      exact Complex.ofReal_injective (by rw [Complex.ofReal_mul]; exact hx)
  refine ⟨fun h t ht => ?_,fun h t ht => (h₀ t ht).mpr (h t⁻¹ (inv_pos.mpr ht))⟩
  simpa only [inv_inv] using (h₀ _ (inv_pos.mpr ht)).mp (h _ (inv_pos.mpr ht))

theorem density_ennreal (h : Space d → ℂ) (x : Space d) :
    symbolDensity h x = ENNReal.ofReal (‖h x‖^2) := by
  rw [symbolDensity,← ofReal_norm,ENNReal.rpow_two,ENNReal.ofReal_pow (norm_nonneg _)]

theorem A1.scale_iff (A : A1 κ h f) (a : ℝ) :
    SpatialHomogeneity f a ↔ HomogeneousSpectrum h a := by
  rw [A.c.scale_iff]
  constructor
  · intro he
    refine ⟨A.a.symbol.1,fun t ht => ?_⟩
    filter_upwards [he t ht] with x hx
    have h' : ‖h (t • x)‖^2 = t^(a-d) * ‖h x‖^2 :=
      Complex.ofReal_injective (by rw [Complex.ofReal_mul]; exact hx)
    rw [density_ennreal,density_ennreal,h',ENNReal.ofReal_mul (by positivity),timePower,
      ENNReal.ofReal_rpow_of_pos ht]
  · intro H t ht
    filter_upwards [H.scale t ht] with x hx
    rw [density_ennreal,density_ennreal,timePower,ENNReal.ofReal_rpow_of_pos ht,
      ← ENNReal.ofReal_mul (by positivity)] at hx
    have he := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp hx
    rw [he,Complex.ofReal_mul]

theorem SpectralPair.homogeneous (A : SpectralPair κ h)
    (hk : SpatialHomogeneity κ ((d:ℝ)-α/2)) : HomogeneousSpectrum h (d-α) := by
  refine ⟨A.symbol.1,fun t ht => ?_⟩
  filter_upwards [(A.scale_iff _).mp hk t ht] with x hx
  rw [density_ennreal,density_ennreal,hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity),mul_pow,← Real.rpow_mul_natCast ht.le,ENNReal.ofReal_mul (by positivity),
    timePower,ENNReal.ofReal_rpow_of_pos ht]
  rw [show ((d:ℝ)-α/2-d)*↑(2:ℕ) = (d:ℝ)-α-d by push_cast; ring]

theorem A1.homogeneous (A : A1 κ h f) (hk : SpatialHomogeneity κ ((d:ℝ)-α/2)) :
    SpatialHomogeneity f (d-α) :=
  (A.scale_iff _).mpr (A.a.homogeneous hk)

end BJ2026
