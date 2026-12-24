module

public import BJ2026.Young

/-!
# Definition 1 and the Picard map for a constant free solution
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


/-- Global Lipschitz constants are part of the data. They may be zero. -/
structure Equation where
  η : ℝ
  σ : ℝ → ℝ
  b : ℝ → ℝ
  Lσ : ℝ≥0
  Lb : ℝ≥0
  noiseLip : LipschitzWith Lσ σ
  driftLip : LipschitzWith Lb b

def Equation.free (e : Equation) (d : ℕ) (Ω : Type*) : LevyIntegration.Field d Ω := fun _ => e.η

/-- One step of (5.1), with the two integrals kept distinct. -/
def Step (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (Z Y : LevyIntegration.Field d Ω) : Prop :=
  ∃ U, Stochastic ξ G κ (e.σ ∘ Z) U ∧ ∀ a : ST d,
    pt Y a =ᵐ[P] (fun _ => e.η) + pt U a + pt (drift G (e.b ∘ Z)) a

/-- All fields are extended to negative times by the constant free value.
The stochastic integral uses the pointwise spatial representative. -/
structure Mild (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (Z : LevyIntegration.Field d Ω) : Prop where
  pred : ξ.Predictable Z
  noise : ∀ a, LiftDomain ξ (lag G a) κ (e.σ ∘ Z)
  ordinary : ∀ a, ∀ᵐ ω ∂P, Integrable (fun u => causal (e.b ∘ Z) a (u,ω)) (dt ⊗ₘ G)
  equation : Step ξ G κ e Z Z

structure Regular (ξ : Noise d P) (Z : LevyIntegration.Field d Ω) : Prop where
  pred : ξ.Predictable Z
  bound : BoundedP P 2 Z
  cont : MeanContinuous P Z

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ}

theorem Step.initial (s : Step ξ G κ e Z Y) (ha : a.1 ≤ 0) :
    pt Y a =ᵐ[P] (fun _ => e.η) := by
  obtain ⟨U,hU,h⟩ := s
  have hh := h a
  rw [drift_zero_time _ _ ha,add_zero] at hh
  filter_upwards [hh,hU.zero_time ha] with ω h1 h2
  simp [h1,h2]

theorem Step.unique (s : Step ξ G κ e Z Y) (s' : Step ξ G κ e Z V) (a : ST d) :
    pt Y a =ᵐ[P] pt V a := by
  obtain ⟨U,hU,h⟩ := s
  obtain ⟨U',hU',h'⟩ := s'
  filter_upwards [h a,h' a,tendstoInMeasure_ae_unique (hU a).2 (hU' a).2] with ω hy hv hu
  simp [hy,hv,hu]

theorem Step.congr (s : Step ξ G κ e Z Y) (he : ∀ a, pt V a =ᵐ[P] pt Y a) :
    Step ξ G κ e Z V := by
  obtain ⟨U,hU,h⟩ := s
  exact ⟨U,hU,fun a => (he a).trans (h a)⟩

theorem free_bound [IsProbabilityMeasure P] (e : Equation) (d : ℕ) (hp : 0 < p) :
    BoundedP P p (e.free d Ω) :=
  fun _ _ => ⟨‖e.η‖ₑ,eNorm_ne_top,fun _ _ => (pnorm_const hp e.η).le⟩

theorem regular_free (e : Equation) (ξ : Noise d P) : Regular ξ (e.free d Ω) := by
  let _ := ξ.isProbability
  refine ⟨predictable_constant _ _,free_bound e d (by norm_num),fun a => ?_⟩
  change Tendsto (fun _ => pnorm P 2 ((fun _ => e.η) - (fun _ => e.η))) (𝓝 a) (𝓝 0)
  rw [sub_self,pnorm_zero]
  exact tendsto_const_nhds

theorem Regular.comp (h : Regular ξ Z) (hf : LipschitzWith L f) :
    Regular ξ (f ∘ Z) := by
  let _ := ξ.isProbability
  exact ⟨predictable_comp h.pred hf.continuous.measurable,
    h.bound.comp h.pred.measurable (by norm_num) hf,h.cont.comp h.pred.measurable hf⟩

theorem MeanContinuous.add (hz : MeanContinuous P Z) (hy : MeanContinuous P Y) :
    MeanContinuous P (Z+Y) := by
  intro a
  have h := (hz a).add (hy a)
  rw [add_zero] at h
  refine en_zero_le h (Eventually.of_forall fun u => ?_)
  change pnorm P 2 (pt Z u + pt Y u - (pt Z a + pt Y a)) ≤ _
  rw [add_sub_add_comm]
  exact pnorm_add (by norm_num) _ _

theorem MeanContinuous.congr (hz : MeanContinuous P Z) (he : ∀ a, pt Y a =ᵐ[P] pt Z a) :
    MeanContinuous P Y :=
  fun a => (hz a).congr' (Eventually.of_forall fun v =>
    (pnorm_congr 2 ((he v).sub (he a))).symm)

variable [IsSFiniteKernel G]

theorem Step.mild (s : Step ξ G κ e Z Z) (b : KernelData G κ)
    (hz : ξ.Predictable Z) (hb : BoundedP P 2 Z) : Mild ξ G κ e Z := by
  let _ := ξ.isProbability
  exact ⟨hz,lag_domain b.toLinearData (predictable_comp hz e.noiseLip.continuous.measurable)
      (hb.comp hz.measurable (by norm_num) e.noiseLip),
    fun a => (drift_integrable b (e.driftLip.continuous.measurable.comp hz.measurable)
      (hb.comp hz.measurable (by norm_num) e.driftLip) a).prod_left_ae,s⟩

theorem step_exists (hw : ξ.White) (b : KernelData G κ) (e : Equation)
    (hz : Regular ξ Z) : ∃ Y, ξ.Predictable Y ∧ MeanContinuous P Y ∧ Step ξ G κ e Z Y := by
  let _ := ξ.isProbability
  have h := hz.comp e.noiseLip
  have g := hz.comp e.driftLip
  obtain ⟨U,hu,hU,hc⟩ := predictable_stochastic hw b h.pred h.bound h.cont
  let V := drift G (e.b ∘ Z)
  have hv : MeanContinuous P V := drift_meanContinuous b g.pred.measurable g.bound g.cont
  obtain ⟨D,hD,he⟩ := predictable_modification (η := 0) hv (drift_adapted g.pred)
    (fun a ha => EventuallyEq.of_eq (drift_zero_time _ _ ha))
  have hf := regular_free e ξ
  refine ⟨e.free d Ω + U + D,(hf.pred.add hu).add hD,(hf.cont.add hc).add (hv.congr he),
    U,hU,fun a => ?_⟩
  exact (EventuallyEq.rfl.add EventuallyEq.rfl).add (he a)

end BJ2026
