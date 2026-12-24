module

public import BJ2026.GreenTranspose
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth multipliers on the nonpositive and positive half-lines
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

open scoped ContDiff
open Function

theorem exp_growth_nonpos {u : Space d → ℝ} (h : u.HasTemperateGrowth)
    (hu : ∀ x, u x ≤ 0) : (Real.exp ∘ u).HasTemperateGrowth := by
  refine h.comp' (t := Iic 0) (by rintro _ ⟨x,rfl⟩; exact hu x)
    (uniqueDiffOn_Iic _) Real.contDiff_exp.contDiffOn ?_
  intro N
  refine ⟨0,1,zero_le_one,fun n _ x hx => ?_⟩
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic _) Real.contDiff_exp.contDiffAt hx,
    iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.norm_of_nonneg (Real.exp_pos x).le,
    pow_zero,one_mul]
  exact Real.exp_le_one_iff.mpr hx

theorem rpow_growth_above_one {u : Space d → ℝ} (h : u.HasTemperateGrowth)
    (hu : ∀ x, 1 ≤ u x) {r : ℝ} (hr : r ≤ 1) :
    (fun x => (u x)^r).HasTemperateGrowth := by
  have hd : ContDiffOn ℝ ∞ (fun x : ℝ => x^r) (Ici 1) :=
    contDiffOn_fun_id.rpow_const_of_ne fun _ hx => (zero_lt_one.trans_le hx).ne'
  refine h.comp' (t := Ici 1) (by rintro _ ⟨x,rfl⟩; exact hu x)
    (uniqueDiffOn_Ici _) hd ?_
  intro N
  refine ⟨1,∑ j ∈ Finset.range (N+1), ‖Polynomial.eval r (descPochhammer ℝ j)‖,
    by positivity,fun n hn x hx => ?_⟩
  have hx' : 1 ≤ x := hx
  have hx₀ := zero_lt_one.trans_le hx'
  have hc : ContDiffAt ℝ n (fun y : ℝ => y^r) x :=
    Real.contDiffAt_rpow_const (Or.inl hx₀.ne')
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) hc hx,
    iteratedDeriv_eq_iterate,Real.iter_deriv_rpow_const,norm_mul,pow_one]
  apply mul_le_mul_of_nonneg
  · exact Finset.single_le_sum (f := fun j => ‖Polynomial.eval r (descPochhammer ℝ j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _),Real.norm_of_nonneg hx₀.le]
    refine (Real.rpow_le_rpow_of_exponent_le hx' (show r - n ≤ 1 by
      exact (sub_le_self _ (Nat.cast_nonneg n)).trans hr)).trans ?_
    rw [Real.rpow_one]
    linarith
  all_goals positivity

theorem heatH_multiplier (d : ℕ) (ht : 0 ≤ t) : (heatH d t).HasTemperateGrowth := by
  let u (x : Space d) := (-t*(2*π)^2/2) * ‖x‖^2
  have hu : u.HasTemperateGrowth := by unfold u; fun_prop
  have hn (x : Space d) : u x ≤ 0 := by
    unfold u
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)) zero_le_two) (sq_nonneg _)
  have he : heatH d t = Complex.ofReal ∘ Real.exp ∘ u := by
    funext x
    simp only [Function.comp_apply,heatH,heatFactor,angular,u]
    congr 2
    ring
  rw [he]
  exact Complex.hasTemperateGrowth_ofReal.comp (exp_growth_nonpos hu hn)

end BJ2026
