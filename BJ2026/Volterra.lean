module

public import BJ2026.Laplace

/-!
# Equation (5.9). Summability for a nonnegative convolution recursion
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {D : ℕ → ℝ → ℝ≥0∞} {k : ℝ → ℝ≥0∞} {T p β : ℝ} {C : ℝ≥0∞}

theorem volterra_geometric (hm : Measurable k) (hβ : 0 ≤ β)
    (h₀ : ∀ t ∈ Icc 0 T, D 0 t ≤ C)
    (h : ∀ n t, t ∈ Icc 0 T → D (n+1) t ≤ ∫⁻ s, D n s * k (t-s) ∂during t)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    D n t ≤ laplace (during T) β k ^ n * C * expo β t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero,one_mul]
    exact (h₀ t ht).trans (le_mul_of_one_le_right zero_le (one_le_expo hβ ht.1))
  | succ n ih =>
    let A := laplace (during T) β k ^ n * C
    refine (h n t ht).trans ?_
    rw [← during_flip t]
    simp only [sub_sub_cancel]
    calc
      _ ≤ ∫⁻ r, A * expo β (t-r) * k r ∂during t := by
        apply lintegral_mono_ae
        filter_upwards [during_mem t] with r hr
        exact mul_le_mul_left (ih (t-r)
          ⟨sub_nonneg.mpr hr.2.le,(sub_le_self _ hr.1.le).trans ht.2⟩) _
      _ = A * expo β t * laplace (during t) β k := by
        rw [laplace,← lintegral_const_mul _ (show Measurable (fun r => expo (-β) r * k r)
          from (expo_meas _).mul hm)]
        exact lintegral_congr fun r => by rw [expo_sub,← mul_assoc A,mul_assoc]
      _ ≤ A * expo β t * laplace (during T) β k :=
        mul_le_mul_right (laplace_mono (during_mono ht.2) β k) _
      _ = _ := by dsimp only [A]; rw [pow_succ]; ring

/-- No time measurability of the spatial suprema is needed for this implication.
The right side of the recursion is an extended lower integral. -/
theorem volterra_summable (hm : Measurable k) (hk : (∫⁻ r, k r ∂during T) ≠ ∞)
    (hC : C ≠ ∞) (h₀ : ∀ t ∈ Icc 0 T, D 0 t ≤ C)
    (h : ∀ n t, t ∈ Icc 0 T → D (n+1) t ≤ ∫⁻ s, D n s * k (t-s) ∂during t)
    (hp : 0 < p) :
    (∑' n, (⨆ t ∈ Icc 0 T, D n t) ^ p⁻¹) ≠ ∞ := by
  obtain ⟨β,hβ,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((laplace_local (during_le T) hm hk).eventually (gt_mem_nhds zero_lt_one))).exists
  let q := laplace (during T) β k
  let B := C * expo β T
  have hf : B ≠ ∞ := ENNReal.mul_ne_top hC (expo_fin β T)
  have hq' : q ^ p⁻¹ < 1 := ENNReal.rpow_lt_one hq (inv_pos.mpr hp)
  have hs : (∑' n : ℕ, (q ^ p⁻¹) ^ n * B ^ p⁻¹) ≠ ∞ := by
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq').ne')
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf)
  refine ne_top_of_le_ne_top hs (tsum_le_tsum fun n => ?_)
  rw [← ENNReal.rpow_mul_natCast,mul_comm p⁻¹,ENNReal.rpow_natCast_mul,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p⁻¹)]
  refine ENNReal.rpow_le_rpow (iSup₂_le fun t ht => ?_) (by positivity)
  rw [show q^n*B = q^n * C * expo β T from (mul_assoc _ _ _).symm]
  exact (volterra_geometric hm hβ.le h₀ h n t ht).trans
    (mul_le_mul_right (expo_mono hβ.le ht.2) _)

end BJ2026
