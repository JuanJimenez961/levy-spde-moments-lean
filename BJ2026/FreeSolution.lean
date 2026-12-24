module

public import BJ2026.Intermittency

/-!
# Zero initial data and the hypotheses of the lower exponent theorem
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


variable {x : Space d} {h : Space d → ℂ} {l : ℝ} [IsSFiniteKernel G]

/-- This also covers the substitution λ = 0 for the Anderson model. -/
theorem free_solution (ξ : Noise d P) (b : KernelData G κ)
    (hσ : e.σ e.η = 0) (hb : e.b e.η = 0) :
    Mild ξ G κ e (e.free d Ω) ∧ UniformMoment P 2 (e.free d Ω) := by
  have r := regular_free e ξ
  refine ⟨Step.mild ?_ b r.pred r.bound,r.bound.uniform (by norm_num) r.pred.measurable⟩
  refine ⟨0,fun a => ?_,fun a => ae_of_all _ fun ω => ?_⟩
  · have h : lift (lag G a) κ (e.σ ∘ e.free d Ω) = 0 := by
      ext z
      simp [lift,liftIntegrand,Equation.free,hσ]
    rw [h]
    exact ξ.isIntegral_zero
  simp [pt,Equation.free,drift,avg,causal,hb]

theorem Mild.equilibrium (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hσ : e.σ e.η = 0) (hb : e.b e.η = 0) (a : ST d) :
    pt Z a =ᵐ[P] fun _ => e.η :=
  s.unique (free_solution ξ b hσ hb).1 hw b (s.bounded (by norm_num) hu) (regular_free e ξ).bound a

theorem Mild.zero_initial (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hη : e.η = 0) (hσ : e.σ 0 = 0) (hb : e.b 0 = 0) :
    (∀ a, pt Z a =ᵐ[P] 0) ∧ ∀ p : ℝ, 0 < p → ∀ x, lyapunov P p Z x = ⊥ := by
  have he (a) : pt Z a =ᵐ[P] 0 := by
    simpa only [hη] using! s.equilibrium hu hw b (hη.symm ▸ hσ) (hη.symm ▸ hb) a
  refine ⟨he,fun p hp x => growth_zero (Eventually.of_forall fun t => ?_)⟩
  exact (moment_eq_zero_iff hp (pt_meas s.pred.measurable _).aemeasurable).mpr (he (t,x))

def absoluteNoise (L : ℝ≥0) : Equation where
  η := 0
  σ r := L * |r|
  b := 0
  Lσ := L
  Lb := 0
  noiseLip := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) L.coe_nonneg
  driftLip := by
    rw [lipschitzWith_iff_dist_le_mul]
    simp

omit [IsSFiniteKernel G] in
theorem zero_initial_counterexample {P₁ : Measure Ω} {ξ₁ : Noise 1 P₁}
    (hw : ξ₁.White) (hv : ξ₁.variance ≠ 0) (ha : 0 < α) (hl : 0 < L) :
    let e := absoluteNoise L
    let G := heatG 1
    let κ := heat 1 (α/2)
    IntermittencyCase G κ ∧ Dominates e.σ L ∧
      (∃ h, SpectralPair κ h ∧ CoordinateDecreasing h ∧
        LowerCondition G h (ξ₁.variance * ‖(L:ℝ)‖ₑ^2)) ∧
      Mild ξ₁ G κ e 0 ∧ UniformMoment P₁ 2 (0 : LevyIntegration.Field 1 Ω) ∧
      ∀ Z, Mild ξ₁ G κ e Z → UniformMoment P₁ 2 Z →
        ∀ x, lyapunov P₁ 2 Z x = ⊥ := by
  have b := heat_case ha
  have hσ : (absoluteNoise L).σ 0 = 0 := by simp [absoluteNoise]
  obtain ⟨h,hs,hd,hc⟩ := b.spectral
  have hL : 0 < (L:ℝ) := hl
  obtain ⟨hf,hu⟩ := free_solution (e := absoluteNoise L) ξ₁ b.data hσ rfl
  refine ⟨b,⟨hL,fun _ => le_rfl⟩,⟨h,hs,hd,hc _
    (mul_ne_zero hv (pow_ne_zero _ (eNorm_ne_zero.mpr hL.ne')))⟩,hf,hu,?_⟩
  exact fun Z s hz => (s.zero_initial hz hw b.data rfl hσ rfl).2 2 zero_lt_two

end BJ2026
