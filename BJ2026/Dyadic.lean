module

public import BJ2026.Window
public import BJ2026.Refinement
public import LevyIntegration.Collision

/-!
# Time partitions and collisions

A mark larger than a prescribed threshold is counted by compensation.
The two-or-more point events are summed over the time cells. Their
combined probability tends to zero by diffuseness of time.
-/

@[expose] public section
open MeasureTheory Set Filter LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal Topology
noncomputable section
namespace BJ2026

def mesh (n : ℕ) : ℝ := (1/2:ℝ)^n
def time (n j : ℕ) : ℝ≥0 := j / (2:ℝ≥0)^n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem time_mono (n : ℕ) : Monotone (time n) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

@[simp] theorem time_zero (n : ℕ) : time n 0 = 0 := by simp [time]

theorem time_double (n j : ℕ) : time (n+1) (2*j) = time n j := by
  unfold time
  push_cast
  rw [pow_succ, mul_comm (2:ℝ≥0) j, mul_div_mul_right _ _ two_ne_zero]

theorem time_end (n T : ℕ) : time n (T*2^n) = T := by
  unfold time
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem time_step (n j : ℕ) : (time n (j+1):ℝ) - time n j = mesh n := by
  simp only [time,mesh,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast]
  push_cast
  rw [div_pow]
  ring

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {R : MarkField d Ω} {K : ℝ}

namespace Box
variable (B : Box ξ)

def size (n : ℕ) := B.T * 2^n

def bin (n j : ℕ) := B.cell (time n j) (time n (j+1))

def collision (n : ℕ) : Set Ω :=
  ⋃ j : Fin (B.size n), {ω | 1 < ξ.N ω (B.bin n j)}

theorem bin_mass (n j : ℕ) :
    ξ.intensity (B.bin n j) = ENNReal.ofReal (mesh n * B.rate) := by
  have h := B.real_cell (time_mono n (Nat.le_succ j))
  rw [time_step] at h
  rw [← h,measureReal_def,ENNReal.ofReal_toReal (B.finite _ _)]
  rfl

theorem collision_bound (n : ℕ) :
    P (B.collision n) ≤ ENNReal.ofReal (B.T * B.rate^2 * mesh n) := by
  have h := mesh_pos n
  have hr := B.rate_nonneg
  unfold collision
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (B.size n), ENNReal.ofReal (mesh n * B.rate) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← B.bin_mass n j]
      exact ξ.collision_probability (B.measurable _ _) (B.finite _ _)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold size mesh
      push_cast
      rw [div_pow, one_pow]
      field_simp

theorem collision_small {ε : ℝ≥0} (he : 0 < ε) :
    ∀ᶠ n in atTop, P (B.collision n) ≤ ε := by
  have ht : Tendsto (fun n => (B.T:ℝ) * B.rate^2 * mesh n) atTop (𝓝 0) := by
    simpa using mesh_zero.const_mul ((B.T:ℝ) * B.rate^2)
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (ε:ℝ) from he))] with n hn
  exact (B.collision_bound n).trans ((ENNReal.ofReal_le_ofReal (le_of_lt hn)).trans_eq
    ENNReal.ofReal_coe_nnreal)

end Box

def exceed (R : MarkField d Ω) (u : ℝ) (ω : Ω) : Set (Mark d) :=
  {a | u < |R ω a|}

def anyJump (ξ : Noise d P) (R : MarkField d Ω) (u : ℝ) : Set Ω :=
  {ω | 1 ≤ ξ.N ω (exceed R u ω)}

def markSize (R : MarkField d Ω) (z : Ω × Mark d) := ‖R z.1 z.2‖ₑ

theorem anyJump_le (hp : ξ.RealPredictable R) {u : ℝ} (hu : 0 ≤ u) :
    P (anyJump ξ R u) ≤ Layer.tail (P.prod ξ.intensity) (markSize R) u := by
  let f (ω : Ω) := (exceed R u ω).indicator (fun _ => (1:ℝ≥0∞))
  have hf : ξ.MarkedPredictable f :=
    hp.test_enn (f := {x : ℝ | u < |x|}.indicator (fun _ => (1:ℝ≥0∞)))
      (measurable_const.indicator (measurableSet_lt measurable_const continuous_abs.measurable))
  have he (ω : Ω) (μ : Measure (Mark d)) : (∫⁻ a, f ω a ∂μ) = μ (exceed R u ω) := by
    rw [show f ω = _ from rfl,lintegral_indicator_const
      (show MeasurableSet (exceed R u ω) from measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hp.path ω))), one_mul]
  have h := mul_meas_ge_le_lintegral₀ hf.aemeasurable 1
  rw [one_mul,ξ.compensation hf] at h
  simp_rw [he] at h
  have hm : Measurable (markSize R) := hp.measurable.eNorm
  rw [Layer.tail,Measure.prod_apply (measurableSet_lt measurable_const hm)]
  refine h.trans_eq (lintegral_congr fun ω => ?_)
  congr 1
  ext a
  simp only [exceed,mem_ofPred,mem_preimage,markSize,Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu]

theorem raw_small {u : ℝ} (hu : 0 ≤ u) {ω : Ω} (hj : ω ∉ anyJump ξ R u)
    (hn : ∀ A, ξ.N ω A < 1 → ξ.N ω A = 0) {C : Set (Mark d)}
    (hc : ξ.N ω C ≤ 1) : |∫ a in C, R ω a ∂ξ.N ω| ≤ u := by
  have hz : ξ.N ω (exceed R u ω) = 0 := hn _ (not_le.mp hj)
  have hb : ∀ᵐ a ∂ξ.N ω, ‖R ω a‖ ≤ u := by
    rw [ae_iff]
    simpa only [Real.norm_eq_abs, not_le,exceed] using hz
  have hfin : ξ.N ω C < ∞ := hc.trans_lt ENNReal.one_lt_top
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const_ae hfin (ae_restrict_of_ae hb)).trans
  exact mul_le_of_le_one_right hu
    ((ENNReal.toReal_mono ENNReal.one_ne_top hc).trans_eq ENNReal.toReal_one)

end BJ2026
