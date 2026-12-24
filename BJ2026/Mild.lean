module

public import BJ2026.FixedPoint

/-!
# Theorems 5.1 and 5.4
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


open WavePLC (pointLimit)

/-- The exact moment condition on the physical interval 0 ≤ t ≤ T. -/
def UniformMoment (P : Measure Ω) (p : ℝ) (Z : LevyIntegration.Field d Ω) :=
  ∀ T : ℝ, 0 < T →
    (⨆ a : ST d, ⨆ _ : a.1 ∈ Icc 0 T, moment P p (pt Z a)) ≠ ∞

theorem BoundedP.uniform (h : BoundedP P p Z) (hp : 0 < p) (hz : Measurable Z) :
    UniformMoment P p Z := by
  intro T hT
  obtain ⟨C,hC,hc⟩ := h T hT
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hC)
    (iSup_le fun a => iSup_le fun ha =>
      (pnorm_le hp (pt_meas hz a).aemeasurable).mp (hc a ha.2))

theorem Mild.bounded (h : Mild ξ G κ e Z) (hp : 0 < p) (hb : UniformMoment P p Z) :
    BoundedP P p Z := by
  let _ := ξ.isProbability
  intro T hT
  let C := ⨆ a : ST d, ⨆ _ : a.1 ∈ Icc 0 T, moment P p (pt Z a)
  have hf : C^p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (hb T hT)
  refine ⟨C^p⁻¹ + ‖e.η‖ₑ,ENNReal.add_ne_top.mpr ⟨hf,eNorm_ne_top⟩,fun a ha => ?_⟩
  rcases le_total 0 a.1 with ht | ht
  · refine le_trans ?_ le_self_add
    rw [pnorm_le hp (pt_meas h.pred.measurable a).aemeasurable,ENNReal.rpow_inv_rpow hp.ne']
    exact le_iSup_of_le a (le_iSup_of_le (show a.1 ∈ Icc 0 T from ⟨ht,ha⟩) le_rfl)
  · rw [pnorm_congr p (h.equation.initial ht),pnorm_const hp]
    exact le_add_self

theorem BoundedP.mem (hb : BoundedP P 2 Z) (hz : Measurable Z) (a : ST d) :
    MemLp (pt Z a) 2 P := by
  obtain ⟨C,hC,h⟩ := hb.before a.1
  have hm : AEMeasurable (pt Z a) P := (pt_meas hz a).aemeasurable
  exact (moment_two_iff hm).mp (ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 2) hC)
    ((pnorm_le (by norm_num : (0:ℝ) < 2) hm).mp (h a le_rfl)))

theorem Regular.L2 (h : Regular ξ Z) :
    ∃ F : ST d → Lp ℝ 2 P, Continuous F ∧ ∀ a, (F a : Ω → ℝ) =ᵐ[P] pt Z a := by
  have hm := pt_meas h.pred.measurable
  have hb := h.bound.mem h.pred.measurable
  refine ⟨fun a => (hb a).toLp _,continuous_iff_continuousAt.mpr (fun a =>
    tendsto_toLp hb (hb a) ?_),fun a => (hb a).coeFn_toLp⟩
  exact moment_zero_limit (by norm_num) (fun v => (hm v).sub (hm a)) (h.cont a)

variable [IsSFiniteKernel G]

/-- Theorem 5.1. The free term in the equation is an arbitrary real number. -/
theorem mildExistUnique (hw : ξ.White) (b : KernelData G κ) (e : Equation) :
    ∃ Z : LevyIntegration.Field d Ω, Mild ξ G κ e Z ∧ UniformMoment P 2 Z ∧
      (∃ F : ST d → Lp ℝ 2 P, Continuous F ∧ ∀ a, (F a : Ω → ℝ) =ᵐ[P] pt Z a) ∧
      ∀ Y, Mild ξ G κ e Y → UniformMoment P 2 Y → ∀ a, pt Z a =ᵐ[P] pt Y a := by
  obtain ⟨X,h⟩ := picard_exists hw b e
  have hs := h.solution hw b
  have hr := h.regular_limit hw b
  exact ⟨_,hs,hr.bound.uniform (by norm_num) hs.pred.measurable,hr.L2,
    fun _ g hg => hs.unique g hw b hr.bound (g.bounded (by norm_num) hg)⟩

theorem Mild.eq_limit {X : ℕ → LevyIntegration.Field d Ω}
    (h : Mild ξ G κ e Z) (hb : UniformMoment P 2 Z) (hw : ξ.White) (b : KernelData G κ)
    (hx : Picard ξ G κ e X) : ∀ a, pt Z a =ᵐ[P] pt (pointLimit X) a :=
  h.unique (hx.solution hw b) hw b (h.bounded (by norm_num) hb) (hx.regular_limit hw b).bound

theorem Mild.regular (h : Mild ξ G κ e Z) (hb : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) : Regular ξ Z := by
  obtain ⟨X,hx⟩ := picard_exists hw b e
  exact ⟨h.pred,h.bounded (by norm_num) hb,
    (hx.regular_limit hw b).cont.congr (h.eq_limit hb hw b hx)⟩

/-- Theorem 5.4. The same solution works for every admissible moment order. -/
theorem solutionMoment (hw : ξ.White) (b : KernelData G κ)
    (h : Mild ξ G κ e Z) (hb : UniformMoment P 2 Z) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) :
    UniformMoment P p Z := by
  obtain ⟨X,hx⟩ := picard_exists hw b e
  refine BoundedP.uniform ?_ (by linarith) h.pred.measurable
  intro T hT
  obtain ⟨B,hB,hb'⟩ := hx.bound hw b hp hm hg T hT
  exact ⟨B,hB,fun a ha => (pnorm_congr p (h.eq_limit hb hw b hx a)).le.trans (hb' a ha)⟩

end BJ2026
