module

public import BJ2026.Mild

/-!
# Definition 1 on the closed positive half-line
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


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}


/-- The two integrals and the almost sure equality are required at each
fixed point of the physical space-time domain. -/
structure MildOn (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (Z : LevyIntegration.Field d Ω) : Prop where
  pred : ξ.Predictable Z
  noise : ∀ a : ST d, 0 ≤ a.1 → LiftDomain ξ (lag G a) κ (e.σ ∘ Z)
  ordinary : ∀ a : ST d, 0 ≤ a.1 →
    ∀ᵐ ω ∂P, Integrable (fun u => causal (e.b ∘ Z) a (u,ω)) (dt ⊗ₘ G)
  equation : ∀ a : ST d, 0 ≤ a.1 → ∃ I : Ω → ℝ,
    ξ.IsIntegral (lift (lag G a) κ (e.σ ∘ Z)) I ∧
    pt Z a =ᵐ[P] (fun _ => e.η) + I + pt (drift G (e.b ∘ Z)) a

def freeExtension (η : ℝ) (Z : LevyIntegration.Field d Ω) : LevyIntegration.Field d Ω :=
  fun z => if 0 ≤ z.1.1 then Z z else η

theorem freeExtension_pred (h : ξ.Predictable Z) (η : ℝ) : ξ.Predictable (freeExtension η Z) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const measurable_fst.fst)
    h.measurable measurable_const,?_⟩
  simpa only [freeExtension,ite_eq_left (NNReal.coe_nonneg _)] using h.predictable

omit [MeasurableSpace Ω] in
theorem freeExtension_pt (Z : LevyIntegration.Field d Ω) (η : ℝ) (ha : 0 ≤ a.1) :
    pt (freeExtension η Z) a = pt Z a := by
  funext ω
  simp [pt,freeExtension,ha]

omit [MeasurableSpace Ω] in
theorem freeExtension_lift (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (η : ℝ)
    (Z : LevyIntegration.Field d Ω) (f : ℝ → ℝ) (a : ST d) :
    lift (lag G a) κ (f ∘ freeExtension η Z) = lift (lag G a) κ (f ∘ Z) := by
  ext z
  by_cases hs : z.1.1 ∈ Ioo 0 a.1
  · simp [lift,liftIntegrand,freeExtension,hs.1.le]
  · simp [lift,lag_out hs]

omit [MeasurableSpace Ω] in
theorem freeExtension_causal (η : ℝ) (Z : LevyIntegration.Field d Ω) (f : ℝ → ℝ) (a : ST d) :
    causal (f ∘ freeExtension η Z) a = causal (f ∘ Z) a := by
  ext z
  by_cases hs : z.1.1 ∈ Ioo 0 a.1
  · simp [causal,hs,freeExtension,sub_nonneg.mpr hs.2.le]
  · simp [causal,hs]

omit [MeasurableSpace Ω] in
theorem freeExtension_drift (G : Kernel ℝ (Space d)) (η : ℝ)
    (Z : LevyIntegration.Field d Ω) (f : ℝ → ℝ) :
    drift G (f ∘ freeExtension η Z) = drift G (f ∘ Z) := by
  funext z
  simp only [drift,freeExtension_causal]

theorem freeExtension_uniform (P : Measure Ω) (p η : ℝ) (Z : LevyIntegration.Field d Ω) :
    UniformMoment P p (freeExtension η Z) ↔ UniformMoment P p Z := by
  unfold UniformMoment
  have he (T : ℝ) :
      (⨆ a : ST d, ⨆ _ : a.1 ∈ Icc 0 T, moment P p (pt (freeExtension η Z) a)) =
       ⨆ a : ST d, ⨆ _ : a.1 ∈ Icc 0 T, moment P p (pt Z a) := by
    refine iSup_congr fun a => iSup_congr fun ha => ?_
    rw [freeExtension_pt Z η ha.1]
  simp_rw [he]

theorem Mild.onNonneg (h : Mild ξ G κ e Z) : MildOn ξ G κ e Z := by
  refine ⟨h.pred,fun a _ => h.noise a,fun a _ => h.ordinary a,fun a _ => ?_⟩
  obtain ⟨U,hU,he⟩ := h.equation
  exact ⟨_,hU a,he a⟩

theorem MildOn.domain (h : MildOn ξ G κ e Z) (a : ST d) :
    LiftDomain ξ (lag G a) κ (e.σ ∘ freeExtension e.η Z) := by
  constructor
  · rw [freeExtension_lift]
    by_cases ha : 0 ≤ a.1
    · exact (h.noise a ha).predictable
    rw [lift_zero_time _ _ _ (le_of_not_ge ha)]
    exact predictable_constant ξ 0
  · have h0 : ∀ᵐ z ∂(base d).prod P, Integrable (liftIntegrand κ (e.σ ∘ Z) z) (lag G a z.1.1) := by
      by_cases ha : 0 ≤ a.1
      · exact (h.noise a ha).absolute
      exact ae_of_all _ (fun z => by
        rw [lag_out (show z.1.1 ∉ Ioo 0 a.1 by simp [Ioo_eq_empty_of_le (le_of_not_ge ha)])]
        exact integrable_zero_measure)
    filter_upwards [h0] with z hz
    by_cases hs : z.1.1 ∈ Ioo 0 a.1
    · apply hz.congr
      exact ae_of_all _ (fun y => by simp [liftIntegrand,freeExtension,hs.1.le])
    rw [lag_out hs]
    exact integrable_zero_measure
  · rw [freeExtension_lift]
    by_cases ha : 0 ≤ a.1
    · exact (h.noise a ha).energy
    rw [lift_zero_time _ _ _ (le_of_not_ge ha)]
    simp [fieldEnergy]

theorem MildOn.step (h : MildOn ξ G κ e Z) :
    Step ξ G κ e (freeExtension e.η Z) (freeExtension e.η Z) := by
  have hi (a : ST d) : ∃ I : Ω → ℝ,
      ξ.IsIntegral (lift (lag G a) κ (e.σ ∘ freeExtension e.η Z)) I ∧
      pt (freeExtension e.η Z) a =ᵐ[P] (fun _ => e.η) + I +
        pt (drift G (e.b ∘ freeExtension e.η Z)) a := by
    rw [freeExtension_lift,freeExtension_drift]
    by_cases ha : 0 ≤ a.1
    · rw [freeExtension_pt _ _ ha]
      exact h.equation a ha
    rw [lift_zero_time _ _ _ (le_of_not_ge ha),drift_zero_time _ _ (le_of_not_ge ha)]
    exact ⟨0,ξ.isIntegral_zero,ae_of_all _ (fun ω => by simp [pt,freeExtension,ha])⟩
  choose I hi he using hi
  exact ⟨fun z => I z.1 z.2,hi,he⟩

/-- The extension convention costs no assumption, even before a moment
bound is imposed. -/
theorem MildOn.extension (h : MildOn ξ G κ e Z) : Mild ξ G κ e (freeExtension e.η Z) := by
  refine ⟨freeExtension_pred h.pred _,h.domain,fun a => ?_,h.step⟩
  rw [freeExtension_causal]
  by_cases ha : 0 ≤ a.1
  · exact h.ordinary a ha
  simp [causal,Ioo_eq_empty_of_le (le_of_not_ge ha)]

theorem MildOn.initial (h : MildOn ξ G κ e Z) (x : Space d) :
    pt Z (0,x) =ᵐ[P] fun _ => e.η := by
  rw [← freeExtension_pt Z e.η (a := (0,x)) le_rfl]
  exact h.step.initial le_rfl

variable [IsSFiniteKernel G]

/-- Uniqueness on the half-line is up to modification at fixed points. -/
theorem MildOn.unique (h : MildOn ξ G κ e Z) (g : MildOn ξ G κ e Y)
    (hw : ξ.White) (b : KernelData G κ) (hz : UniformMoment P 2 Z)
    (hy : UniformMoment P 2 Y) (ha : 0 ≤ a.1) : pt Z a =ᵐ[P] pt Y a := by
  rw [← freeExtension_pt Z e.η ha,← freeExtension_pt Y e.η ha]
  exact h.extension.unique g.extension hw b (h.extension.bounded (by norm_num)
    ((freeExtension_uniform _ _ _ _).mpr hz)) (g.extension.bounded (by norm_num)
    ((freeExtension_uniform _ _ _ _).mpr hy)) a

end BJ2026
