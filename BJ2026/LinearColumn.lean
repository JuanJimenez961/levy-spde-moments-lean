module

public import BJ2026.RowConsequences
public import BJ2026.Criterion
public import BJ2026.ShiftIntegral

/-!
# Definition 3 and Remark 6. Deterministic convolution for a distributional Green function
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


variable {x : Space d} {h : Space d → ℂ} {l : ℝ}

variable {D₀ : ST d → ℝ} {g : ℝ → Space d → ℂ} {z : ST d} {v : Space d}

def columnPower (D : ST d → ℝ) (p t : ℝ) :=
  moment volume p (fun y => D (t,y))

def columnMoment (D : ST d → ℝ) (p t : ℝ) :=
  ∫⁻ s, columnPower D p s ∂during t

def columnLag (D : ST d → ℝ) (a z : ST d) :=
  if z.1 ∈ Ioo 0 a.1 then D (a-z) else 0

structure LocalColumn (D : ST d → ℝ) : Prop where
  meas : Measurable D
  finite : ∀ T, 0 < T → columnMoment D 2 T ≠ ∞

structure FourierColumn (g : ℝ → Space d → ℂ) (h : Space d → ℂ) (D : ST d → ℝ) : Prop where
  meas : Measurable D
  transform : ∀ᵐ t ∂dt,
    WeakTransform (fun y => (D (t,y):ℂ)) (fun u => g t u * h u)
  finite : ∀ T, 0 < T → (∫⁻ t, ∫⁻ u, ‖g t u‖ₑ ^ (2:ℝ) * ‖h u‖ₑ ^ (2:ℝ) ∂volume
    ∂during T) ≠ ∞

theorem FourierColumn.plancherel (b : FourierColumn g h D₀) (T : ℝ) :
    columnMoment D₀ 2 T = ∫⁻ t, ∫⁻ u, ‖g t u‖ₑ ^ (2:ℝ) * ‖h u‖ₑ ^ (2:ℝ) ∂volume ∂during T := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mono (during_le T) b.transform] with t ht
  simpa only [columnPower,moment,power2,← ofReal_norm,Complex.norm_real] using
    linear_two (g := g t) (h := h) ht

theorem FourierColumn.local (b : FourierColumn g h D₀) : LocalColumn D₀ :=
  ⟨b.meas,fun T ht => (b.plancherel T).trans_ne (b.finite T ht)⟩

theorem columnLag_meas (hd : Measurable D₀) (a : ST d) : Measurable (columnLag D₀ a) :=
  Measurable.ite (measurable_fst measurableSet_Ioo) (hd.comp (measurable_const.sub measurable_id))
    measurable_const

theorem columnLag_moment (hd : Measurable D₀) (hp : 0 < p) (a : ST d) :
    moment (base d) p (columnLag D₀ a) = columnMoment D₀ p a.1 := by
  rw [moment,base,lintegral_prod _ ((columnLag_meas hd a).eNorm.pow_const _).aemeasurable,
    columnMoment,← during_flip,← during_restrict,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo 0 a.1
  · rw [indicator_of_mem hs,columnPower,moment,← lintegral_sub_left_eq_self _ a.2]
    have e (x : Space d) : a-(s,a.2-x) = (a.1-s,x) := Prod.ext rfl (sub_sub_cancel _ _)
    simp only [columnLag,hs,ite_true,e]
  · simp [columnLag,hs,ENNReal.zero_rpow_of_pos hp]

theorem LocalColumn.mem (b : LocalColumn D₀) (a : ST d) :
    MemLp (columnLag D₀ a) 2 (base d) := by
  have hf : columnMoment D₀ 2 a.1 ≠ ∞ := by
    rcases lt_or_ge 0 a.1 with ha|ha
    · exact b.finite _ ha
    · simp [columnMoment,during_zero ha]
  have h := (moment_finite_iff zero_lt_two (columnLag_meas b.meas a).aemeasurable).mp
    ((columnLag_moment b.meas zero_lt_two a).trans_ne hf)
  simpa using h

def LinearSolution (ξ : Noise d P) (D : ST d → ℝ) (V : LevyIntegration.Field d Ω) :=
  ∀ a, ξ.IsIntegral (deterministic (columnLag D a)) (pt V a)

theorem linear_exists (hw : ξ.White) (b : LocalColumn D₀) : ∃ V, LinearSolution ξ D₀ V := by
  choose I _ hi _ using fun a => hw.exists_integral
    (ξ.deterministic_predictable (columnLag_meas b.meas a)) (ξ.deterministic_energy (b.mem a))
  exact ⟨fun z => I z.1 z.2, hi⟩

theorem LinearSolution.isometry (s : LinearSolution ξ D₀ V) (hw : ξ.White)
    (b : LocalColumn D₀) (a : ST d) :
    moment P 2 (pt V a) = ξ.variance * columnMoment D₀ 2 a.1 := by
  let _ := ξ.isProbability
  rw [moment,hw.energy_eq (ξ.deterministic_predictable (columnLag_meas b.meas a))
    (ξ.deterministic_energy (b.mem a)) (s a),deterministic_energy_eq,
    ← columnLag_moment b.meas zero_lt_two a]
  rfl

theorem LinearSolution.criterion (s : LinearSolution ξ D₀ V) (hw : ξ.White)
    (b : LocalColumn D₀) (hp : 2 ≤ p) (a : ST d) :
    moment P p (pt V a) ≠ ∞ ↔ columnMoment D₀ 2 a.1 = 0 ∨ ξ.ν = 0 ∨
      (markMoment ξ.ν p ≠ ∞ ∧ columnMoment D₀ p a.1 ≠ ∞) := by
  let _ := ξ.sigmaFinite
  have hm := columnLag_meas b.meas a
  have hp' : 0 < p := by linarith
  rw [detMomentIff hw hm (b.mem a) (s a) hp,intensity,marked_finite_iff ξ.noZero hm hp',
    ← columnLag_moment b.meas zero_lt_two,← columnLag_moment b.meas hp',
    moment_eq_zero_iff zero_lt_two hm.aemeasurable,moment_finite_iff hp' hm.aemeasurable]

theorem LinearSolution.bound (s : LinearSolution ξ D₀ V) (hw : ξ.White)
    (b : LocalColumn D₀) (hp : 2 ≤ p) (t : ℝ) :
    maxMoment P p V t ≤ rosConstant ξ.ν p *
      (columnMoment D₀ 2 t ^ (p/2) + columnMoment D₀ p t) := by
  let _ := ξ.isProbability
  refine iSup_le (fun x => ?_)
  have hr := poissonRosenthal hw hp (ξ.deterministic_predictable (columnLag_meas b.meas (t,x)))
    (ξ.deterministic_energy (b.mem (t,x))) (s (t,x))
  rwa [whiteCost_det,columnLag_moment b.meas zero_lt_two,
    columnLag_moment b.meas (show 0 < p by linarith)] at hr

theorem LinearSolution.stationary (s : LinearSolution ξ D₀ V) (b : LocalColumn D₀)
    (v : Space d) : Equivariant ξ v V := by
  intro a
  have he : deterministic (columnLag D₀ (move v a)) =
      shiftField (-v) (evaluate (translated ξ v)
        (fun z => columnLag D₀ a z.1)) := by
    funext z
    simp only [deterministic,shiftField,evaluate,columnLag,move]
    congr 2
    exact Prod.ext rfl (show a.2 + v - z.1.2 = a.2 - (z.1.2 + -v) by abel)
  have h := s (move v a)
  rw [he] at h
  exact integral_pair (F := fun z => columnLag D₀ a z.1)
    ((columnLag_meas b.meas a).comp measurable_fst) (s a) h

end BJ2026
