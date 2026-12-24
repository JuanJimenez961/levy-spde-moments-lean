module

public import BJ2026.Propagation

/-!
# Iteration of the covariance operator with nonnegative coefficients
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {t s : ℝ} {x y r : Space d} {A B : ℝ → Space d → ℝ≥0∞}
    {C c : ℝ≥0∞}

theorem lintegral_mixture {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {F : ℕ → I → ℝ≥0∞} (hf : ∀ n, Measurable (F n)) (w : ℕ → ℝ≥0∞) (k : ℕ) :
    (∫⁻ a, ∑ j ∈ Finset.range k, w j * F j a ∂μ) =
      ∑ j ∈ Finset.range k, w j * ∫⁻ a, F j a ∂μ := by
  rw [lintegral_finsetSum _ (f := fun j a => w j * F j a)
    (fun j _ => measurable_const.mul (hf j))]
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hf j)

theorem spatialStep_mix {μ : Measure (Space d)} [SFinite μ] {F : ℕ → Space d → ℝ≥0∞}
    (hk : Measurable κ) (hf : ∀ j, Measurable (F j)) (w : ℕ → ℝ≥0∞) (k : ℕ) (r : Space d) :
    spatialStep μ κ (fun u => ∑ j ∈ Finset.range k, w j * F j u) r =
      ∑ j ∈ Finset.range k, w j * spatialStep μ κ (F j) r := by
  let H (j : ℕ) (u v : Space d) := F j (r-u+v)*auto κ (r-u+v)
  have hm (j) : Measurable (Function.uncurry (H j)) :=
    ((hf j).mul (auto_meas hk)).comp
      ((measurable_const.sub measurable_fst).add measurable_snd)
  change _ = ∑ j ∈ Finset.range k, w j * ∫⁻ u, ∫⁻ v, H j u v ∂μ ∂μ
  rw [← lintegral_mixture (F := fun j u => ∫⁻ v, H j u v ∂μ) (μ := μ)
    (fun j => (hm j).lintegral_prod_right) w k]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_mixture (F := fun j => H j u)
    (fun j => (hm j).comp measurable_prodMk_left) w k]
  refine lintegral_congr fun v => ?_
  simp only [Finset.sum_mul,mul_assoc,H]

variable [IsSFiniteKernel G]

theorem propagate_mix {F : ℕ → ℝ → Space d → ℝ≥0∞}
    (hk : Measurable κ) (hf : ∀ j, Measurable (Function.uncurry (F j)))
    (w : ℕ → ℝ≥0∞) (k : ℕ) (t : ℝ) (r : Space d) :
    propagate G κ (fun s u => ∑ j ∈ Finset.range k, w j * F j s u) t r =
      ∑ j ∈ Finset.range k, w j * propagate G κ (F j) t r := by
  have hm (j) : Measurable (fun s => spatialStep (G (t-s)) κ (F j s) r) :=
    spatialStep_meas hk (hf j) (measurable_const.sub measurable_id) measurable_id measurable_const
  unfold propagate
  rw [← lintegral_mixture hm w k]
  exact lintegral_congr fun s => spatialStep_mix hk (F := fun j => F j s)
    (fun j => (hf j).comp measurable_prodMk_left) w k r

def pairSum (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (C c : ℝ≥0∞) (n : ℕ)
    (t : ℝ) (r : Space d) :=
  ∑ j ∈ Finset.range (n+1), C*c^j * iteratePair G κ j t r

theorem pairSum_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hk : Measurable κ)
    (C c : ℝ≥0∞) (n : ℕ) (s : ℝ) : Measurable (pairSum G κ C c n s) :=
  Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul
    ((iteratePair_meas G hk j).comp (measurable_prodMk_left (x := s))))

theorem pairSum_zero (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (C c : ℝ≥0∞)
    (t : ℝ) (x : Space d) :
    pairSum G κ C c 0 t x = C := by simp [pairSum,iteratePair]

theorem pairSum_succ (hk : Measurable κ) (C c : ℝ≥0∞) (n : ℕ) (t : ℝ) (r : Space d) :
    pairSum G κ C c (n+1) t r = C + c * propagate G κ (pairSum G κ C c n) t r := by
  unfold pairSum
  rw [Finset.sum_range_succ',propagate_mix hk (iteratePair_meas G hk) (fun j => C*c^j),
    Finset.mul_sum,add_comm]
  simp only [iteratePair,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_succ]
  ac_rfl

theorem pairSum_step (hk : Measurable κ) (C c D : ℝ≥0∞) (n : ℕ) (t : ℝ) (x y : Space d) :
    C + c * pairIntegral (lag G (t,x)) (lag G (t,y)) κ
      (fun s u v => D * pairSum G κ C (c*D) n s (u-v)) =
    pairSum G κ C (c*D) (n+1) t (x-y) := by
  rw [pairSum_succ hk,pairIntegral_lag hk
    (A := fun s r => D * pairSum G κ C (c*D) n s r)
    (fun s => measurable_const.mul (pairSum_meas G hk _ _ n s))]
  unfold pairSum
  simp_rw [Finset.mul_sum,← mul_assoc D]
  rw [propagate_mix hk (iteratePair_meas G hk) (fun j => D * C * (c*D)^j),
    propagate_mix hk (iteratePair_meas G hk) (fun j => C * (c*D)^j),Finset.mul_sum,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

end BJ2026
