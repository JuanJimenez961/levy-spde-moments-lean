module

public import BJ2026.Reflect
public import BJ2026.LagDomain

/-!
# Adaptedness, continuity and predictable versions of stochastic convolutions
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


variable {V : LevyIntegration.Field d Ω} {I J : Ω → ℝ}

theorem white_diff (hw : ξ.White) (hz : ξ.Predictable Z) (hy : ξ.Predictable Y)
    (ez : fieldEnergy Z P ≠ ∞) (ey : fieldEnergy Y P ≠ ∞)
    (hi : ξ.IsIntegral Z I) (hj : ξ.IsIntegral Y J) :
    moment P 2 (I-J) = ξ.variance * moment ((base d).prod P) 2 (Z-Y) := by
  let _ := ξ.isProbability
  have h := (fieldEnergy_ne_top_iff (hz.sub hy).measurable).mpr
    (((fieldEnergy_ne_top_iff hz.measurable).mp ez).sub
      ((fieldEnergy_ne_top_iff hy.measurable).mp ey))
  exact (hw.energy_eq (hz.sub hy) h (ξ.linear hz hy hi hj)).trans
    (congrArg (ξ.variance * ·) (fieldEnergy_prod (hz.sub hy).measurable))

theorem Stochastic.zero_time (hu : Stochastic ξ G κ Z U) (ha : a.1 ≤ 0) :
    pt U a =ᵐ[P] 0 := by
  have h := hu a
  rw [lift_zero_time G κ Z ha] at h
  exact tendstoInMeasure_ae_unique h.2 ξ.isIntegral_zero.2

theorem Stochastic.congr (hu : Stochastic ξ G κ Z U) (he : ∀ a, pt V a =ᵐ[P] pt U a) :
    Stochastic ξ G κ Z V :=
  fun a => WavePLC.integral_of_ae_eq (hu a) (he a).symm

variable [IsSFiniteKernel G]

theorem Stochastic.adapted (hu : Stochastic ξ G κ Z U) (hz : ξ.Predictable Z)
    (hk : Measurable κ) (a : ST d) : Measurable[ξ.F a.1.toNNReal] (pt U a) := by
  have hi := hu a
  rw [← lift_upTo G κ Z a] at hi
  exact hi.adapted_at (lift_predictable _ hk hz)

theorem Stochastic.meas (hu : Stochastic ξ G κ Z U) (hz : ξ.Predictable Z)
    (hk : Measurable κ) (a : ST d) : Measurable (pt U a) :=
  (hu.adapted hz hk a).mono (ξ.F.le _) le_rfl

theorem Stochastic.continuous (hu : Stochastic ξ G κ Z U)
    (hw : ξ.White) (b : KernelData G κ) (hz : ξ.Predictable Z)
    (hb : BoundedP P 2 Z) (hc : MeanContinuous P Z) : MeanContinuous P U := by
  let _ := ξ.isProbability
  intro a
  have h := lag_domain b.toLinearData hz hb
  have hm := hu.meas hz b.meas
  have eh := moment_zero_limit (by norm_num : (0:ℝ) < 2) (fun v =>
    (h v).predictable.measurable.sub (h a).predictable.measurable)
    (lift_meanContinuous b hz.measurable hb hc a)
  refine pnorm_zero_limit (by norm_num : (0:ℝ) < 2) (fun v => (hm v).sub (hm a)) ?_
  refine (en_mul_zero hw.finite eh).congr' (Eventually.of_forall fun v => ?_)
  exact (white_diff hw (h v).predictable (h a).predictable (h v).energy (h a).energy
    (hu v) (hu a)).symm

theorem predictable_stochastic (hw : ξ.White) (b : KernelData G κ) (hz : ξ.Predictable Z)
    (hb : BoundedP P 2 Z) (hc : MeanContinuous P Z) :
    ∃ U, ξ.Predictable U ∧ Stochastic ξ G κ Z U ∧ MeanContinuous P U := by
  obtain ⟨U,h⟩ := stochastic_exists hw b.toLinearData hz hb
  have hu := h.continuous hw b hz hb hc
  obtain ⟨V,hv,he⟩ := predictable_modification (η := 0) hu (h.adapted hz b.meas)
    (fun _ ha => h.zero_time ha)
  exact ⟨V,hv,h.congr he,(h.congr he).continuous hw b hz hb hc⟩

theorem Stochastic.moment (hu : Stochastic ξ G κ Z U) (hw : ξ.White)
    (b : LinearData G κ) (hz : ξ.Predictable Z) (hp : 2 ≤ p)
    (a : ST d) {M : ℝ → ℝ≥0∞} (hm : Measurable M)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ M u.1)
    (he : weighted (lag G a) κ M 2 ≠ ∞) :
    BJ2026.moment P p (pt U a) ≤ rosConstant ξ.ν p *
      (weighted (lag G a) κ M 2 ^ (p/2) + weighted (lag G a) κ M p) := by
  apply momentIntegral hw hp b.meas (WavePLC.predictable_past hz a) hm
    (past_envelope (by linarith) hz.measurable h) he
  rw [past_lift]
  exact hu a

end BJ2026
