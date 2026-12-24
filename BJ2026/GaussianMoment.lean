module

public import BJ2026.WalshLimit

/-!
# The Gaussian two-point recursion and its limit
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

variable {U V : LevyIntegration.Field d Ω} {C D₀ : ℝ≥0∞} {β : ℝ}
  {Seq : ℕ → LevyIntegration.Field d Ω}

variable [IsSFiniteKernel G]

theorem WalshStep.twoPoint (s : WalshStep w G κ η θ Z Y) (b : LinearData G κ)
    (hz : Regular w.clock Z) (t : ℝ) (x y : Space d) :
    BJ2026.twoPoint P Y t x y = η^2 + θ^2 *
      ∫ z, lift (lag G (t,x)) κ Z z * lift (lag G (t,y)) κ Z z ∂(base d).prod P := by
  let _ := w.probability
  let H (x : Space d) := lift (lag G (t,x)) κ Z
  let I (x : Space d) := ⇑(w.walsh (H x))
  have hm (x) : MemLp (H x) 2 ((base d).prod P) :=
    (lag_plus b hz.pred hz.bound (t,x)).memLp
  have hp (x) : w.clock.Predictable (H x) := lift_predictable _ b.meas hz.pred
  have hi (x) : MemLp (fun ω => I x ω * θ) 2 P := (Lp.memLp _).mul_const θ
  have hc (x) : (∫ ω, I x ω * θ ∂P) = 0 := by
    rw [integral_mul_const,w.walsh_mean (hm x),zero_mul]
  calc
    _ = ∫ ω, (η + I x ω * θ) * (η + I y ω * θ) ∂P := by
      apply integral_congr_ae
      filter_upwards [s (t,x),s (t,y)] with ω hx hy
      exact congrArg₂ (· * ·) hx hy
    _ = _ := by
      rw [centered_product (hi x) (hi y) (hc x) (hc y),← w.walsh_inner (hp x) (hm x)
        (hp y) (hm y),← integral_const_mul]
      exact congrArg (η^2 + ·) (integral_congr_ae (ae_of_all _ fun ω => by unfold I; ring))

theorem WalshStep.pair (s : WalshStep w G κ η θ Z Y) (b : LinearData G κ)
    (hz : Regular w.clock Z) (hn : ∀ x, 0 ≤ κ x) (hp : positivePair P Z) (t : ℝ) (x y : Space d) :
    0 ≤ BJ2026.twoPoint P Y t x y ∧
    expPair P Y t x y = ‖η‖ₑ^2 + ‖θ‖ₑ^2 *
      pairIntegral (lag G (t,x)) (lag G (t,y)) κ (expPair P Z) := by
  let _ := w.probability
  have hv := lag_plus b hz.pred hz.bound
  obtain ⟨h₁,h₂⟩ := pair_lift (hv (t,x)) (hv (t,y)) hn hp
  rw [expPair,s.twoPoint b hz]
  refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h₁),?_⟩
  rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) h₁),
    ENNReal.ofReal_mul (sq_nonneg θ),h₂,ofReal_sq,ofReal_sq]

theorem WalshPicard.pair (h : WalshPicard w G κ η θ Seq) (b : LinearData G κ)
    (hn : ∀ x, 0 ≤ κ x) (n : ℕ) :
    positivePair P (Seq n) ∧ ∀ t x y, expPair P (Seq n) t x y =
      pairSum G κ (‖η‖ₑ^2) (‖θ‖ₑ^2) n t (x-y) := by
  let _ := w.probability
  induction n with
  | zero =>
    rw [h.start]
    simp [positivePair,expPair,twoPoint,pairSum_zero,← sq,sq_nonneg,ofReal_sq]
  | succ n ih =>
    have hh := (h.step n).pair b (h.regular n) hn ih.1
    refine ⟨fun t x y => (hh t x y).1,fun t x y => ?_⟩
    have he : expPair P (Seq n) = fun s u v =>
        pairSum G κ (‖η‖ₑ^2) (‖θ‖ₑ^2) n s (u-v) := funext fun s =>
      funext fun u => funext fun v => ih.2 s u v
    rw [(hh t x y).2,he]
    simpa only [mul_one,one_mul] using
      pairSum_step (G := G) b.meas (‖η‖ₑ^2) (‖θ‖ₑ^2) 1 n t x y

theorem WalshPicard.moment_limit (h : WalshPicard w G κ η θ Seq) (b : LinearData G κ)
    (s : GaussianSolution w G κ η θ Z) (a : ST d) :
    Tendsto (fun n => moment P 2 (pt (Seq n) a)) atTop (𝓝 (moment P 2 (pt Z a))) := by
  have hm (n) := (h.regular n).bound.mem (h.regular n).pred.measurable a
  have hz := s.bound.mem s.pred.measurable a
  obtain ⟨B,hB,hc⟩ := h.compare b s a.1
  have ht : Tendsto (fun n => pnorm P 2 (pt (Seq n) a - pt Z a)) atTop (𝓝 0) :=
    en_zero_le (ratio_limit hB) (Eventually.of_forall fun n =>
      (pnorm_comm _ _).le.trans (hc n a le_rfl))
  have hl := ht.ennrpow_const 2
  rw [ENNReal.zero_rpow_of_pos zero_lt_two] at hl
  have hu := tendsto_toLp hm hz (hl.congr' (Eventually.of_forall fun n =>
    pnorm_pow zero_lt_two ((hm n).aemeasurable.sub hz.aemeasurable)))
  simp_rw [fun n => moment_norm (hm n),moment_norm hz]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hu.norm.pow 2)

theorem GaussianSolution.second (s : GaussianSolution w G κ η θ Z) (b : KernelData G κ)
    {h : Space d → ℂ} (A : SpectralPair κ h) (br : ∀ t, 0 < t → RapidMeasure (G t))
    (hn : ∀ x, 0 ≤ κ x) (t : ℝ) (x : Space d) :
    moment P 2 (pt Z (t,x)) = momentSeries G h (‖η‖ₑ^2) (‖θ‖ₑ^2) t := by
  obtain ⟨X,hX⟩ := walsh_picard w b η θ
  rw [momentSeries,← physical_series_eq A br hn b.linear]
  refine tendsto_nhds_unique (hX.moment_limit b.toLinearData s (t,x))
    ((pairSum_limit G κ (‖η‖ₑ^2) (‖θ‖ₑ^2) t).congr' (Eventually.of_forall fun n => ?_))
  have hm := (hX.regular n).bound.mem (hX.regular n).pred.measurable (t,x)
  simpa only [sub_self,pair_diag t x hm] using (hX.pair b.toLinearData hn n).2 t x x |>.symm

end BJ2026
