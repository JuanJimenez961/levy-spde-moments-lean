module

public import BJ2026.WalshIntegral

/-!
# The Gaussian stochastic convolution in the spatial lift representation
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

def GaussianWhite.convolution (w : GaussianWhite d P) (G : Kernel ℝ (Space d))
    (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω) : LevyIntegration.Field d Ω :=
  fun z => w.walsh (lift (lag G z.1) κ Z) z.2

def WalshStep (w : GaussianWhite d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (η θ : ℝ) (Z Y : LevyIntegration.Field d Ω) :=
  ∀ a, pt Y a =ᵐ[P] (fun ω => η + pt (w.convolution G κ Z) a ω * θ)

structure GaussianSolution (w : GaussianWhite d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (η θ : ℝ) (Z : LevyIntegration.Field d Ω) : Prop where
  pred : w.clock.Predictable Z
  bound : BoundedP P 2 Z
  eq : WalshStep w G κ η θ Z Z

theorem walsh_difference {X X' H H' : Ω → ℝ}
    (he : X =ᵐ[P] fun ω => η + H ω * θ) (he' : X' =ᵐ[P] fun ω => η + H' ω * θ) :
    pnorm P 2 (X-X') = ‖θ‖ₑ * pnorm P 2 (H-H') := by
  rw [← pnorm_mul]
  apply pnorm_congr
  filter_upwards [he,he'] with ω h h'
  simp [h,h',sub_mul]

variable [IsSFiniteKernel G]

theorem GaussianWhite.conv_adapted (w : GaussianWhite d P) (b : LinearData G κ)
    (hz : w.clock.Predictable Z) (hb : BoundedP P 2 Z) (a : ST d) :
    Measurable[w.F a.1.toNNReal] (pt (w.convolution G κ Z) a) := by
  apply w.walsh_adapted (lift_predictable _ b.meas hz) (lag_plus b hz hb a).memLp
  intro z h
  have hn : z.1.1 ∉ Ioo 0 a.1 := fun hh =>
    h.not_ge (hh.2.le.trans (Real.le_coe_toNNReal _))
  simp [lift,lag_out hn]

theorem GaussianWhite.conv_continuous (w : GaussianWhite d P) (b : KernelData G κ)
    (h : Regular w.clock Z) : MeanContinuous P (w.convolution G κ Z) := by
  let _ := w.probability
  have hm (a : ST d) := (lag_plus b.toLinearData h.pred h.bound a).memLp
  have hp (a : ST d) := lift_predictable (lag G a) b.meas h.pred
  intro a
  refine (lift_meanContinuous b h.pred.measurable h.bound h.cont a).congr'
    (Eventually.of_forall fun v => ?_)
  exact (w.walsh_diff (hp v) (hm v) (hp a) (hm a)).symm

theorem walsh_step_exists (w : GaussianWhite d P) (b : KernelData G κ)
    (h : Regular w.clock Z) (η θ : ℝ) :
    ∃ Y, w.clock.Predictable Y ∧ MeanContinuous P Y ∧ WalshStep w G κ η θ Z Y := by
  let _ := w.probability
  let X := w.convolution G κ Z
  let V : LevyIntegration.Field d Ω := fun z => η + X z * θ
  have hv : MeanContinuous P V := by
    intro a
    refine (en_mul_zero (eNorm_ne_top (x := θ)) (w.conv_continuous b h a)).congr'
      (Eventually.of_forall fun u => ?_)
    exact (walsh_difference (η := η) (H := pt X u) (H' := pt X a)
      (X := pt V u) (X' := pt V a) EventuallyEq.rfl EventuallyEq.rfl).symm
  have ha (a : ST d) : Measurable[w.clock.F a.1.toNNReal] (pt V a) :=
    measurable_const.add ((w.conv_adapted b.toLinearData h.pred h.bound a).mul measurable_const)
  have h₀ (a : ST d) (ht : a.1 ≤ 0) : pt V a =ᵐ[P] fun _ => η := by
    have he : pt X a =ᵐ[P] 0 := by
      change ⇑(w.walsh (lift (lag G a) κ Z)) =ᵐ[P] 0
      rw [lift_zero_time _ _ _ ht,w.walsh_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [he] with ω hω
    change η + pt X a ω * θ = _
    simp [hω]
  obtain ⟨Y,hY,he⟩ := predictable_modification (ξ := w.clock) hv ha h₀
  exact ⟨Y,hY,hv.congr he,he⟩

end BJ2026
