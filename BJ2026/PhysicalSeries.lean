module

public import BJ2026.PairBounds

/-!
# Physical-space second moment series and its nonlinear lower bound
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


variable {x : Space d} {l : ℝ} {X : ℕ → LevyIntegration.Field d Ω}

/-- The whole series, including the order zero term. -/
def physicalSeries (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (c : ℝ≥0∞) (t : ℝ) :=
  ∑' j : ℕ, c^j * iteratePair G κ j t 0

theorem pairSum_limit (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (C c : ℝ≥0∞) (t : ℝ) :
    Tendsto (fun n => pairSum G κ C c n t 0) atTop (𝓝 (C * physicalSeries G κ c t)) := by
  rw [physicalSeries,← ENNReal.tsum_mul_left]
  simp only [pairSum,mul_assoc]
  exact (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)

variable [IsSFiniteKernel G]

theorem Picard.toLp (hx : Picard ξ G κ e X) (s : Mild ξ G κ e Z)
    (hu : UniformMoment P 2 Z) (hw : ξ.White) (b : KernelData G κ)
    (a : ST d) (hm : ∀ n, MemLp (pt (X n) a) 2 P) (hz : MemLp (pt Z a) 2 P) :
    Tendsto (fun n => (hm n).toLp _) atTop (𝓝 (hz.toLp _)) := by
  obtain ⟨B,hB,h⟩ := hx.error hw b le_rfl hw.finite b.linear a.1
  have ht : Tendsto (fun n => pnorm P 2 (pt (X n) a - pt Z a)) atTop (𝓝 0) := by
    refine en_zero_le (ratio_limit hB) (Eventually.of_forall fun n => ?_)
    rw [pnorm_congr _ (EventuallyEq.sub (EventuallyEq.rfl) (s.eq_limit hu hw b hx a))]
    exact (eLpNorm_sub_comm _ _ _ _).le.trans (h n a le_rfl)
  apply tendsto_toLp
  have hh := ht.ennrpow_const 2
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  exact hh.congr' (Eventually.of_forall fun n => pnorm_pow (by norm_num)
    ((hm n).aemeasurable.sub hz.aemeasurable))

theorem Picard.moment_limit (hx : Picard ξ G κ e X) (s : Mild ξ G κ e Z)
    (hu : UniformMoment P 2 Z) (hw : ξ.White) (b : KernelData G κ) (a : ST d) :
    Tendsto (fun n => moment P 2 (pt (X n) a)) atTop (𝓝 (moment P 2 (pt Z a))) := by
  have hm (n) := (hx.regular n).bound.mem (hx.regular n).pred.measurable a
  have hz := (s.regular hu hw b).bound.mem s.pred.measurable a
  simp_rw [fun n => moment_norm (hm n),moment_norm hz]
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((hx.toLp s hu hw b a hm hz).norm.pow 2)

theorem Mild.second_lower (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (h : Dominates e.σ l) (t : ℝ) (x : Space d) :
    ‖e.η‖ₑ^2 * physicalSeries G κ (ξ.variance * ‖l‖ₑ^2) t ≤ moment P 2 (pt Z (t,x)) := by
  apply le_of_tendsto (pairSum_limit _ _ _ _ _)
  refine Eventually.of_forall fun n => ?_
  simpa only [sub_self,pair_diag t x ((s.regular hu hw b).bound.mem s.pred.measurable _)] using
    s.compare hu hw b hn hb h n t x x

theorem Mild.second_linear (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (h : ∀ r, e.σ r = l*r) (t : ℝ) (x : Space d) :
    moment P 2 (pt Z (t,x)) = ‖e.η‖ₑ^2 * physicalSeries G κ (ξ.variance * ‖l‖ₑ^2) t := by
  obtain ⟨X,hx⟩ := picard_exists hw b e
  refine tendsto_nhds_unique (hx.moment_limit s hu hw b (t,x))
    ((pairSum_limit G κ (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) t).congr'
    (Eventually.of_forall fun n => ?_))
  have hm := (hx.regular n).bound.mem (hx.regular n).pred.measurable (t,x)
  simpa only [sub_self,pair_diag t x hm] using (hx.linear_pair hw b.toLinearData hn hb h n).2 t x x |>.symm

end BJ2026
