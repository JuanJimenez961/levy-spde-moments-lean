module

public import BJ2026.LinearColumn

/-!
# Continuity and a predictable version for the general deterministic stochastic convolution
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


def cutColumn (D : ST d → ℝ) (T : ℝ) (z : ST d) :=
  if z.1 ∈ Ioo 0 T then D z else 0

theorem cutColumn_meas (hm : Measurable D₀) (T : ℝ) : Measurable (cutColumn D₀ T) :=
  Measurable.ite (measurable_fst measurableSet_Ioo) hm measurable_const

theorem cutColumn_mem (b : LocalColumn D₀) (ht : 0 < T) :
    MemLp (cutColumn D₀ T) 2 volume := by
  have hm := cutColumn_meas b.meas T
  have e : moment volume 2 (cutColumn D₀ T) = columnMoment D₀ 2 T := by
    rw [moment,Measure.volume_eq_prod,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable,
      columnMoment,during,← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo 0 T <;> simp [cutColumn,ht,indicator,columnPower,moment]
  simpa using (moment_finite_iff zero_lt_two hm.aemeasurable).mp (e.trans_ne (b.finite T ht))

theorem cutColumn_lag (D : ST d → ℝ) (ha : a.1 ≤ T) (hz : 0 < z.1) :
    columnLag D a z = cutColumn D T (a-z) := by
  have h : z.1 ∈ Ioo 0 a.1 ↔ (a-z).1 ∈ Ioo 0 T := by
    simp only [mem_Ioo,Prod.fst_sub]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simp only [columnLag,cutColumn,h]

theorem columnLag_continuous (b : LocalColumn D₀) (a : ST d) :
    Tendsto (fun u => moment (base d) 2 (columnLag D₀ u - columnLag D₀ a)) (𝓝 a) (𝓝 0) := by
  let _ := stHaar d
  let T := max 1 (a.1+1)
  have ht : 0 < T := lt_sup_of_lt_left zero_lt_one
  have ha : a.1 < T := lt_sup_of_lt_right (by linarith)
  let F := cutColumn D₀ T
  have he : Tendsto (fun u => u-a) (𝓝 a) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (show Tendsto id (𝓝 a) (𝓝 a) from
      tendsto_id).sub (tendsto_const_nhds (x := a))
  refine en_zero_le ((shift_moment_zero (cutColumn_mem b ht)).comp he) ?_
  filter_upwards [nhds_time ha] with u hu
  change _ ≤ moment volume 2 (fun z => F (z+(u-a)) - F z)
  rw [moment,moment,← lintegral_sub_left_eq_self (fun z => ‖F (z+(u-a))-F z‖ₑ ^ (2:ℝ)) a]
  refine le_trans ?_ (lintegral_mono' (base_le_volume d) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [base_positive d] with z hz
  rw [Pi.sub_apply,cutColumn_lag _ hu hz,cutColumn_lag _ ha.le hz,
    show a-z+(u-a) = u-z by abel]

theorem LinearSolution.adapted (s : LinearSolution ξ D₀ V) (b : LocalColumn D₀)
    (a : ST d) : Measurable[ξ.F a.1.toNNReal] (pt V a) := by
  have e : Noise.upTo a.1.toNNReal (deterministic (Ω := Ω) (columnLag D₀ a)) =
      deterministic (columnLag D₀ a) := by
    funext z
    by_cases hs : z.1.1 ∈ Ioo 0 a.1
    · simp [Noise.upTo,Real.coe_toNNReal _ (hs.1.trans hs.2).le,hs.1,hs.2.le]
    · simp [Noise.upTo,indicator,deterministic,columnLag,hs]
  have hi := s a
  rw [← e] at hi
  exact hi.adapted_at (ξ.deterministic_predictable (columnLag_meas b.meas _))

theorem LinearSolution.zero (s : LinearSolution ξ D₀ V) (ha : a.1 ≤ 0) :
    pt V a =ᵐ[P] 0 := by
  have hi := s a
  have e : deterministic (Ω := Ω) (columnLag D₀ a) = 0 := by
    funext z
    simp [deterministic,columnLag,Ioo_eq_empty_of_le ha]
  rw [e] at hi
  exact tendstoInMeasure_ae_unique hi.2 ξ.isIntegral_zero.2

theorem LinearSolution.continuous (s : LinearSolution ξ D₀ V) (hw : ξ.White)
    (b : LocalColumn D₀) : MeanContinuous P V := by
  let _ := ξ.isProbability
  intro a
  have hm (u : ST d) : Measurable (pt V u) := (s.adapted b u).mono (ξ.F.le _) le_rfl
  refine pnorm_zero_limit zero_lt_two (fun u => (hm u).sub (hm a)) ?_
  refine (en_mul_zero hw.finite (columnLag_continuous b a)).congr'
    (Eventually.of_forall fun u => ?_)
  have h := hw.energy_eq
    (ξ.deterministic_predictable ((columnLag_meas b.meas u).sub (columnLag_meas b.meas a)))
    (ξ.deterministic_energy ((b.mem u).sub (b.mem a)))
    (ξ.linear (ξ.deterministic_predictable (columnLag_meas b.meas u))
      (ξ.deterministic_predictable (columnLag_meas b.meas a)) (s u) (s a))
  rw [deterministic_energy_eq] at h
  exact h.symm

theorem linear_predictable (hw : ξ.White) (b : LocalColumn D₀) :
    ∃ V, ξ.Predictable V ∧ LinearSolution ξ D₀ V ∧ MeanContinuous P V ∧
      ∀ v, Equivariant ξ v V := by
  obtain ⟨U,h⟩ := linear_exists hw b
  obtain ⟨V,hv,he⟩ := predictable_modification (η := 0) (h.continuous hw b)
    (h.adapted b) (fun _ ha => h.zero ha)
  have s : LinearSolution ξ D₀ V := fun a => WavePLC.integral_of_ae_eq (h a) (he a).symm
  exact ⟨V,hv,s,s.continuous hw b,s.stationary b⟩

theorem linear_powers {A B : ℝ} (hw : ξ.White) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (b : LocalColumn D₀) (s : LinearSolution ξ D₀ V)
    (h₂ : PowerEstimate (columnPower D₀ 2) A) (h : PowerEstimate (columnPower D₀ p) B) :
    TwoPowers (maxMoment P p V) (p/2*A) B := by
  obtain ⟨C,hC,c⟩ := h₂.integral
  obtain ⟨D,hD,d⟩ := h.integral
  exact twoPowers_of_le (H := columnMoment D₀ 2) (J := columnMoment D₀ p)
    (rosConstant_finite hw hp hm) hC hD (by linarith) (fun _ _ => s.bound hw b hp _) c d

end BJ2026
