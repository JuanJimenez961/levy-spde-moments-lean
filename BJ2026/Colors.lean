module

public import BJ2026.KernelSemigroup
public import BJ2026.Lower

/-!
# Coordinate monotonicity and positivity of the three spectral densities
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

theorem angular_mono {x y : Space d} (h : ∀ i, |x i| ≤ |y i|) : angular x ≤ angular y := by
  unfold angular
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simp only [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

theorem symbolDensity_mono {u v : ℂ} (e : ‖v‖ ≤ ‖u‖) :
    ‖v‖ₑ ^ (2:ℝ) ≤ ‖u‖ₑ ^ (2:ℝ) := by
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal e) (by norm_num)

theorem heat_decreasing (d : ℕ) (ha : 0 < a) : CoordinateDecreasing (heatH d a) := by
  refine ⟨_,EventuallyEq.rfl,fun x y h => symbolDensity_mono ?_⟩
  rw [heatH,heatH,Complex.norm_real,Complex.norm_real,heatFactor,heatFactor,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (angular_nonneg x) (angular_mono h) _)
      (neg_nonpos.mpr ha.le)) (by norm_num))

theorem bessel_decreasing (d : ℕ) (ha : 0 < a) : CoordinateDecreasing (besselH d a) := by
  refine ⟨_,EventuallyEq.rfl,fun x y h => symbolDensity_mono ?_⟩
  rw [besselH,besselH,Complex.norm_real,Complex.norm_real,besselFactor,besselFactor,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right
    (pow_le_pow_left₀ (angular_nonneg x) (angular_mono h) _) _) (by linarith)

theorem riesz_decreasing (hd : 0 < d) (ha : 0 < a) : CoordinateDecreasing (rieszH d a) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun x => (ENNReal.ofReal (angular x) ^ (-a)) ^ (2:ℕ),?_,?_⟩
  · filter_upwards [show ∀ᵐ x : Space d, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
    have hm := angular_pos hx
    rw [symbolDensity,rieszH,eNorm_complex_ofReal,rieszFactor,
      Real.eNorm_of_nonneg (Real.rpow_nonneg hm.le _),← ENNReal.ofReal_rpow_of_pos hm,
      ENNReal.rpow_two]
  · intro x y h
    dsimp only
    rw [ENNReal.rpow_neg,ENNReal.rpow_neg]
    exact pow_le_pow_left₀ zero_le (ENNReal.inv_le_inv.mpr
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (angular_mono h)) ha.le)) _

theorem heatH_nonzero (a : ℝ) (x : Space d) : heatH d a x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem besselH_nonzero (a : ℝ) (x : Space d) : besselH d a x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem rieszH_nonzero (a : ℝ) (hx : x ≠ 0) : rieszH d a x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (angular_pos hx) _).ne'

def unitBox (d : ℕ) : PositiveBox d := ⟨fun _ => 1,fun _ => zero_lt_one⟩

theorem PositiveBox.volume_pos (D : PositiveBox d) : 0 < volume D.region := by
  let U := ⋂ i : Fin d, (fun x : Space d => x i) ⁻¹' Ioo (D.a i) (2*D.a i)
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hu : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun i => 3*D.a i/2),mem_iInter.mpr fun i => ?_⟩
    change D.a i < 3*D.a i/2 ∧ 3*D.a i/2 < 2*D.a i
    constructor <;> linarith [D.pos i]
  exact (ho.measure_pos volume hu).trans_le
    (measure_mono fun _ hx i => Ioo_subset_Icc_self (mem_iInter.mp hx i))

theorem PositiveBox.ne_zero (D : PositiveBox d) (hd : 0 < d) (hx : x ∈ D.region) : x ≠ 0 := by
  rintro rfl
  let i : Fin d := ⟨0,hd⟩
  exact (D.pos i).not_ge (hx i).1

theorem upsilon_pos (D : PositiveBox d) (hd : 0 < d) (hm : Measurable h)
    (hn : ∀ x, x ≠ 0 → h x ≠ 0) : 0 < upsilon h D 0 := by
  have h' : Measurable (fun u => greenWeight 0 u * symbolDensity h u) :=
    (greenWeight_meas _).mul (symbolDensity_meas hm)
  rw [upsilon,lintegral_pos_iff_support h',Measure.restrict_apply' D.meas]
  refine D.volume_pos.trans_le (measure_mono fun x hx => ⟨?_,hx⟩)
  have hv := hn x (D.ne_zero hd hx)
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.rpow_pos (eNorm_pos.mpr hv) eNorm_ne_top).ne'

end BJ2026
