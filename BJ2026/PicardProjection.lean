module

public import BJ2026.AndersonChaos

/-!
# Poisson projections of a single Anderson Picard step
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

variable {h : Space d → ℂ} {c : Space d → ℝ}

open scoped RealInnerProductSpace
variable {l : ℝ} {j n : ℕ} [IsSFiniteKernel G]

theorem marked_coefficient_zero (b : LinearData G κ) (hz : Regular ξ Z)
    (h : ∀ a, ∀ h : MemLp (pt Z a) 2 P, coefficient ξ n (h.toLp _) = 0)
    (a : ST d) (hm : MemLp (nextField G κ l Z a) 2 (P.prod ξ.intensity)) :
    fieldCoefficient ξ n (hm.toLp _) = 0 := by
  let _ := ξ.isProbability
  have hk : HasKernel ξ Z n (fun _ => 0) := by
    intro a ha
    simp [h a ha,sym]
  have he : fieldCoefficient ξ n (hm.toLp _) = partialSym 0 := by
    apply field_coeff_of_test
    intro B
    rw [FieldBox.value,inner_sections,inner_zero_right,mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [next_pair b hz.pred.measurable hz.bound ξ a l B.box.value] with z h₁
    rw [h₁]
    simp only [hk.test hz B.box,inner_zero_right,mul_zero,zero_mul,integral_zero,Pi.zero_apply]
  simpa [partialSym] using he

theorem Picard.innovation (h : Picard ξ G κ e X) (hw : ξ.White) (hf : PoissonFiltration ξ)
    (b : LinearData G κ) (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r)
    (j : ℕ) (a : ST d) (hm : MemLp (pt (X (j+1)) a) 2 P) :
    ∃ hv : MemLp (nextField G κ l (X j) a) 2 (P.prod ξ.intensity),
      Skorohod ξ (hv.toLp _) (hm.toLp _ - freeVector ξ e.η) := by
  have hs := (h.regular j).comp e.noiseLip
  exact (h.step j).innovation hw hf hb hl a (lag_domain b hs.pred hs.bound a) hm

omit [IsSFiniteKernel G] in
theorem Picard.start_vector (h : Picard ξ G κ e X) (a : ST d)
    (hm : MemLp (pt (X 0) a) 2 P) :
    hm.toLp _ = freeVector ξ e.η := by
  apply Lp.ext
  refine hm.coeFn_toLp.trans ?_
  rw [h.start]
  exact (freeVector_ae ξ e.η).symm

theorem Picard.scalar_mem (h : Picard ξ G κ e X) (hw : ξ.White) (hf : PoissonFiltration ξ)
    (b : LinearData G κ) (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r)
    (j : ℕ) (a : ST d) (hm : MemLp (pt (X j) a) 2 P) : hm.toLp _ ∈ scalarSpace ξ := by
  cases j with
  | zero => rw [h.start_vector]; exact freeVector_mem ξ e.η
  | succ j =>
    obtain ⟨_,H⟩ := h.innovation hw hf b hb hl j a hm
    simpa only [sub_add_cancel] using (scalarSpace ξ).add_mem H.value (freeVector_mem ξ e.η)

theorem Picard.chaos_coefficient (h : Picard ξ G κ e X) (hw : ξ.White)
    (hf : PoissonFiltration ξ) (b : LinearData G κ) (hb : e.b = 0)
    (hl : ∀ r, e.σ r = l*r) (j n : ℕ) (a : ST d) (hm : MemLp (pt (X j) a) 2 P) :
    coefficient ξ n (hm.toLp _) =
      if n ≤ j then sym (andersonKernel hw b e.η l n a) else 0 := by
  induction j generalizing n a with
  | zero =>
    rw [h.start_vector]
    cases n with
    | zero => rw [ite_eq_left le_rfl,freeVector_coeff hw b e.η l a]
    | succ n => rw [ite_eq_right (Nat.not_succ_le_zero _),freeVector_succ]
  | succ j ih =>
    obtain ⟨hv,H⟩ := h.innovation hw hf b hb hl j a hm
    cases n with
    | zero =>
      have h0 : coefficient ξ 0 (hm.toLp _ - freeVector ξ e.η) = 0 := H.kernels.mean_zero
      rw [map_sub,sub_eq_zero] at h0
      rw [ite_eq_left (Nat.zero_le _),h0,freeVector_coeff hw b e.η l a]
    | succ n =>
      have hs : coefficient ξ (n+1) (hm.toLp _ - freeVector ξ e.η) =
          sym (fieldCoefficient ξ n (hv.toLp _)) := H.kernels.coefficient n
      rw [map_sub,freeVector_succ,sub_zero] at hs
      simp only [hs,Nat.succ_le_succ_iff]
      split_ifs with hn
      · have hk : HasKernel ξ (X j) n (andersonKernel hw b e.η l n) := by
          intro u hu
          rw [ih n u hu,ite_eq_left hn]
        rw [marked_coefficient hw b (h.regular j) hk a hv,sym_partialSym]
      · have hk (u : ST d) (hu : MemLp (pt (X j) u) 2 P) :
            coefficient ξ n (hu.toLp _) = 0 := by
          rw [ih n u hu,ite_eq_right hn]
        rw [marked_coefficient_zero b (h.regular j) hk a hv]
        simp [sym]

/-- The jth Picard iterate is precisely the finite chaos expansion
through order j, starting with the constant free solution. -/
theorem Picard.chaos_truncation (h : Picard ξ G κ e X) (hw : ξ.White)
    (hf : PoissonFiltration ξ) (b : LinearData G κ) (hb : e.b = 0)
    (hl : ∀ r, e.σ r = l*r) (j : ℕ) (a : ST d) (hm : MemLp (pt (X j) a) 2 P) :
    hm.toLp _ = ∑ n ∈ Finset.range (j+1),
      multiple ξ n (sym (andersonKernel hw b e.η l n a)) := by
  have hs := poisson_expansion (h.scalar_mem hw hf b hb hl j a hm)
  have hz (n : ℕ) (hn : n ∉ Finset.range (j+1)) :
      multiple ξ n (scalarKernels ξ (hm.toLp _) n) = 0 := by
    have hn' : ¬ n ≤ j := fun hn' => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))
    change multiple ξ n (coefficient ξ n (hm.toLp _)) = 0
    rw [h.chaos_coefficient hw hf b hb hl j n a hm,ite_eq_right hn',map_zero]
  refine (hs.unique (hasSum_sum_of_ne_finset_zero hz)).trans (Finset.sum_congr rfl ?_)
  intro n hn
  change multiple ξ n (coefficient ξ n (hm.toLp _)) = _
  rw [h.chaos_coefficient hw hf b hb hl j n a hm,
    ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]

theorem Picard.chaos_increment (h : Picard ξ G κ e X) (hw : ξ.White)
    (hf : PoissonFiltration ξ) (b : LinearData G κ) (hb : e.b = 0)
    (hl : ∀ r, e.σ r = l*r) (j : ℕ) (a : ST d)
    (hm : MemLp (pt (X j) a) 2 P) (hm' : MemLp (pt (X (j+1)) a) 2 P) :
    hm'.toLp _ - hm.toLp _ =
      multiple ξ (j+1) (sym (andersonKernel hw b e.η l (j+1) a)) := by
  rw [h.chaos_truncation hw hf b hb hl _ _ hm',h.chaos_truncation hw hf b hb hl _ _ hm,
    Finset.sum_range_succ,add_sub_cancel_left]

omit [IsSFiniteKernel G] in
theorem Skorohod.smul {U : Lp ℝ 2 (P.prod ξ.intensity)} {I : Lp ℝ 2 P}
    (h : Skorohod ξ U I) (l : ℝ) : Skorohod ξ (l • U) (l • I) := by
  refine ⟨(fieldSpace ξ).smul_mem _ h.field,(scalarSpace ξ).smul_mem _ h.value,fun F hF => ?_⟩
  rw [real_inner_smul_right,real_inner_smul_right,h.duality F hF]

/-- The coefficient is outside the divergence, as in the Picard formula.
The integrand in this statement contains the jump size but no coefficient. -/
theorem Picard.divergence_step (h : Picard ξ G κ e X) (hw : ξ.White)
    (hf : PoissonFiltration ξ) (b : LinearData G κ) (hb : e.b = 0)
    (hl : ∀ r, e.σ r = l*r) (j : ℕ) (a : ST d) (hm : MemLp (pt (X (j+1)) a) 2 P) :
    ∃ hv : MemLp (Function.uncurry (jump (lift (lag G a) κ (X j)))) 2 (P.prod ξ.intensity),
      ∃ I : Lp ℝ 2 P, Skorohod ξ (hv.toLp _) I ∧ hm.toLp _ = freeVector ξ e.η + l • I := by
  let _ := ξ.isProbability
  have hz := h.regular j
  have hp := lag_plus b hz.pred hz.bound a
  have hv := hp.jump_mem hw
  have hh := (lag_domain b hz.pred hz.bound a).predictable.jump
  obtain ⟨I,hi,hd⟩ := divergenceIto_exists hf hh hv
  obtain ⟨hv',hd'⟩ := h.innovation hw hf b hb hl j a hm
  have he : hv'.toLp _ = l • hv.toLp _ := by
    apply Lp.ext
    filter_upwards [hv'.coeFn_toLp,Lp.coeFn_smul l (hv.toLp _),hv.coeFn_toLp] with z h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,h₃]
    rcases z with ⟨ω,q⟩
    rw [nextField_eq]
    simp only [Function.uncurry_apply_pair,jump,lift,liftIntegrand,stamp,smul_eq_mul]
    ring
  rw [he] at hd'
  refine ⟨hv,_,hd,?_⟩
  rw [add_comm (freeVector ξ e.η)]
  exact sub_eq_iff_eq_add.mp (hd'.unique (hd.smul l))

end BJ2026
