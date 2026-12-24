module

public import BJ2026.PicardLimit

/-!
# Existence and uniqueness in the locally bounded second-moment class
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


open WavePLC (pointLimit)
variable {X : ℕ → LevyIntegration.Field d Ω}

theorem pnorm_triangle (hp : 1 ≤ p) (f g h : Ω → ℝ) :
    pnorm P p (f-h) ≤ pnorm P p (f-g) + pnorm P p (g-h) := by
  simpa only [sub_add_sub_cancel] using pnorm_add (P := P) hp (f-g) (g-h)

theorem pnorm_comm (f g : Ω → ℝ) : pnorm P p (f-g) = pnorm P p (g-f) :=
  eLpNorm_sub_comm _ _ _ _

theorem pnorm_zero_sub {f g : Ω → ℝ} (hp : 0 < p) (h : pnorm P p (f-g) ≤ 0) :
    f =ᵐ[P] g := by
  have hh := (eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hp)).mp (le_zero_iff.mp h)
  filter_upwards [hh] with ω hω
  exact sub_eq_zero.mp hω

theorem meanContinuous_of_uniform (hx : ∀ n, MeanContinuous P (X n))
    (h : ∀ T, ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n : ℕ, ∀ a : ST d, a.1 ≤ T →
      pnorm P 2 (pt Z a - pt (X n) a) ≤ WavePLC.ratio 1 ^ n * B) : MeanContinuous P Z := by
  intro a
  obtain ⟨B,hB,hb⟩ := h (a.1+1)
  have ht := (ratio_limit hB).add (ratio_limit hB)
  rw [add_zero] at ht
  apply tendsto_order.mpr
  refine ⟨fun _ h => (not_lt_of_ge zero_le h).elim,fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let C := WavePLC.ratio 1 ^ n * B
  have h1 := ((hx n a).const_add C).add_const C
  rw [add_zero] at h1
  have ha := lt_add_one a.1
  filter_upwards [nhds_time ha,h1.eventually (gt_mem_nhds hn)] with v hv he
  have hp : (1:ℝ) ≤ 2 := by norm_num
  refine lt_of_le_of_lt ?_ he
  refine (pnorm_triangle hp _ (pt (X n) a) _).trans (add_le_add
    ((pnorm_triangle hp _ (pt (X n) v) _).trans (add_le_add (hb n v hv) le_rfl)) ?_)
  rw [pnorm_comm]
  exact hb n a ha.le

variable [IsSFiniteKernel G]

theorem Picard.regular_limit (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ) :
    Regular ξ (pointLimit X) :=
  ⟨h.pred,h.bound hw b le_rfl hw.finite b.linear,
    meanContinuous_of_uniform (fun n => (h.regular n).cont) (h.error hw b le_rfl hw.finite b.linear)⟩

theorem Picard.fixed (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ) :
    Step ξ G κ e (pointLimit X) (pointLimit X) := by
  let _ := ξ.isProbability
  have hr := h.regular_limit hw b
  obtain ⟨Y,hy,_,sy⟩ := step_exists hw b e hr
  apply sy.congr
  intro a
  obtain ⟨B,hB,he⟩ := h.error hw b le_rfl hw.finite b.linear a.1
  obtain ⟨β,hβ,hq⟩ := small_contraction hw b e le_rfl hw.finite b.linear a.1
  have hp : (0:ℝ) < 2 := by norm_num
  have hf := ENNReal.mul_ne_top hB (expo_fin β (max a.1 0))
  have ht := ((ratio_limit hB).add (ratio_limit hf)).comp (tendsto_add_atTop_nat 1)
  rw [add_zero] at ht
  refine pnorm_zero_sub hp (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
  have h1 := sy.lip (h.step n) hw b hr.pred (h.regular n).pred hr.bound (h.regular n).bound
    le_rfl hβ.le le_rfl (ENNReal.mul_ne_top (ratio_fin n) hB) (WeightedOn.of_const hβ.le (he n))
  have h2 := h1.mono (mul_le_mul_left hq _)
  refine (pnorm_triangle (by norm_num : (1:ℝ) ≤ 2) _ (pt (X (n+1)) a) _).trans
    (add_le_add (he (n+1) a le_rfl) ?_)
  rw [pnorm_comm]
  rw [pow_succ',← mul_assoc, mul_assoc (WavePLC.ratio 1) _ B]
  exact h2 a le_rfl

theorem Picard.solution (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ) :
    Mild ξ G κ e (pointLimit X) := by
  have hr := h.regular_limit hw b
  exact (h.fixed hw b).mild b hr.pred hr.bound

theorem Mild.unique (h : Mild ξ G κ e Z) (g : Mild ξ G κ e Y)
    (hw : ξ.White) (b : KernelData G κ) (hz : BoundedP P 2 Z) (hy : BoundedP P 2 Y)
    (a : ST d) : pt Z a =ᵐ[P] pt Y a := by
  obtain ⟨β,hβ,hq⟩ := small_contraction hw b e le_rfl hw.finite b.linear a.1
  obtain ⟨C,hC,hb⟩ := (hz.sub (by norm_num) hy).before a.1
  have H (n : ℕ) : WeightedOn P 2 β a.1 (Z-Y) (WavePLC.ratio 1 ^ n * C) := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact WeightedOn.of_const hβ.le hb
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (h.equation.lip g.equation hw b h.pred g.pred hz hy le_rfl hβ.le le_rfl
        (ENNReal.mul_ne_top (ratio_fin n) hC) ih).mono (mul_le_mul_left hq _)
  refine pnorm_zero_sub (by norm_num : (0:ℝ) < 2) (ge_of_tendsto
    (ratio_limit (ENNReal.mul_ne_top hC (expo_fin β (max a.1 0))))
    (Eventually.of_forall fun n => ?_))
  rw [← mul_assoc]
  exact H n a le_rfl

end BJ2026
