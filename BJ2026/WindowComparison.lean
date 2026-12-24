module

public import BJ2026.TimeWindows

/-!
# Continuity, positivity and high-frequency limits of the weighted spectral windows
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

variable {L : ℝ → ℝ → ℝ} {R₀ : ℝ}

theorem window_limit_of_square (hl : Tendsto (fun r => r^2 * symbolWindow L T r)
    atTop (𝓝 a)) : Tendsto (weightedWindow L T) atTop (𝓝 a) := by
  have hi : Tendsto (fun r : ℝ => 1 + (r^2)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def,add_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).const_add (1:ℝ)
  have h := hi.mul hl
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [weightedWindow]
  field_simp
  ring

theorem heat_window_limit (ht : 0 < T) :
    Tendsto (weightedWindow heatFactor T) atTop (𝓝 1) := by
  apply window_limit_of_square
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop ht)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,heat_window T hr.ne',neg_mul]
  field_simp

theorem wave_window_limit (T : ℝ) :
    Tendsto (weightedWindow waveFactor T) atTop (𝓝 (T/2)) := by
  have hs : Tendsto (fun r => Real.sin (2*T*r) / (4*r)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [Function.comp_apply,abs_div,abs_of_pos (by positivity : 0 < 4*r),div_le_iff₀ (by positivity)]
    field_simp
    linarith [Real.abs_sin_le_one (2*T*r)]
  apply window_limit_of_square
  have h := hs.const_sub (T/2)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [wave_window T hr.ne']
  field_simp

structure WindowComparison (L : ℝ → ℝ → ℝ) (T : ℝ) : Prop where
  joint : Continuous (Function.uncurry L)
  bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ r, 0 ≤ r → a ≤ weightedWindow L T r ∧ weightedWindow L T r ≤ b

theorem window_comparison (hl : Continuous (Function.uncurry L)) (ht : 0 < T)
    (hp : ∀ r, 0 ≤ r → 0 < weightedWindow L T r) (ha : 0 < a)
    (he : Tendsto (weightedWindow L T) atTop (𝓝 a)) : WindowComparison L T := by
  have hc : Continuous (weightedWindow L T) :=
    (continuous_const.add (continuous_id.pow 2)).mul (symbolWindow_cont hl ht)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (he.eventually
    (Ioo_mem_nhds (half_lt_self ha) (lt_add_of_pos_right a zero_lt_one)))
  have hn : (Icc 0 (max 0 R)).Nonempty := nonempty_Icc.mpr (le_max_left _ _)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  refine ⟨hl,min (weightedWindow L T x) (a/2),max (weightedWindow L T y) (a+1),
    lt_min (hp x hx.1) (half_pos ha),(hp y hy.1).trans_le (le_max_left _ _),fun r hr => ?_⟩
  rcases le_total R r with h|h
  · exact ⟨(min_le_right _ _).trans (hR r h).1.le,(hR r h).2.le.trans (le_max_right _ _)⟩
  · have h' : r ∈ Icc 0 (max 0 R) := ⟨hr,h.trans (le_max_right _ _)⟩
    exact ⟨(min_le_left _ _).trans (hmin h'),(hmax h').trans (le_max_left _ _)⟩

theorem heat_window_comparison (ht : 0 < T) : WindowComparison heatFactor T :=
  window_comparison heat_joint_factor ht (fun _ => heat_window_pos ht) zero_lt_one
    (heat_window_limit ht)

theorem wave_window_comparison (ht : 0 < T) : WindowComparison waveFactor T :=
  window_comparison wave_joint_factor ht (fun _ => wave_window_pos ht) (half_pos ht)
    (wave_window_limit T)

end BJ2026
