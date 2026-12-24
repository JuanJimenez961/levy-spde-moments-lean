module

public import BJ2026.PredictableSpace
public import BJ2026.PlusProduct

/-!
# Equation (5.14). Isometric realization of the weighted Banach space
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


variable [Fact (1 ≤ ENNReal.ofReal p)]

def reweight (β : ℝ) (Z : LevyIntegration.Field d Ω) : LevyIntegration.Field d Ω :=
  fun z => Real.exp (β*z.1.1) * Z z

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem reweight_pred (β : ℝ) (hz : ξ.Predictable Z) : ξ.Predictable (reweight β Z) :=
  predictable_product (ξ.deterministic_predictable
    (show Measurable (fun z : ST d => Real.exp (β*z.1)) from
      (measurable_const.mul measurable_fst).exp)) hz

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem reweight_norm (P : Measure Ω) (p β : ℝ) (Z : LevyIntegration.Field d Ω) (a : ST d) :
    pnorm P p (pt (reweight β Z) a) = expo β a.1 * pnorm P p (pt Z a) := by
  change eLpNorm (Real.exp (β*a.1) • pt Z a) (ENNReal.ofReal p) P = _
  rw [eLpNorm_const_smul,Real.eNorm_of_nonneg (Real.exp_pos _).le]
  rfl

variable {F J : UniformLp d P p}

theorem IsVersion.weighted (h : IsVersion F (reweight (-β) Z)) (a : NonnegPoint d) :
    ‖F a‖ₑ = expo (-β) a.val.1 * pnorm P p (pt Z a.val) := by
  rw [Lp.eNorm_def,eLpNorm_congr_ae (h a)]
  exact reweight_norm P p _ Z a.val

theorem IsVersion.norm (h : IsVersion F (reweight (-β) Z)) :
    weightedNorm P p β Z = ‖F‖ₑ := by
  have hl : weightedNorm P p β Z ≤ ‖F‖ₑ := by
    refine iSup₂_le fun a ha => ?_
    exact (h.weighted ⟨a,ha⟩).symm.le.trans
      (eNorm_le_iff_norm_le.mpr (lp.norm_apply_le_norm ENNReal.top_ne_zero F _))
  have hf := ne_top_of_le_ne_top (eNorm_ne_top (x := F)) hl
  refine le_antisymm hl ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hf]
  refine lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun a => ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hf,ofReal_norm,h.weighted]
  exact le_iSup₂_of_le a.val a.property le_rfl

theorem IsVersion.eq_iff (h : IsVersion F (reweight (-β) Z))
    (g : IsVersion J (reweight (-β) Y)) :
    F = J ↔ ∀ a : ST d, 0 ≤ a.1 → pt Z a =ᵐ[P] pt Y a := by
  constructor
  · rintro rfl a ha
    filter_upwards [h ⟨a,ha⟩,g ⟨a,ha⟩] with ω hω gω
    exact mul_left_cancel₀ (Real.exp_pos _).ne' (hω.symm.trans gω)
  · intro he
    refine lp.ext (funext fun a => Lp.ext ((h a).trans (EventuallyEq.trans ?_ (g a).symm)))
    filter_upwards [he a.val a.property] with ω hω using congrArg (Real.exp (-β*a.val.1) * ·) hω

theorem weightedSpace_iff (hz : ξ.Predictable Z) :
    weightedNorm P p β Z ≠ ∞ ↔
      ∃ F : predictableSpace ξ p, IsVersion F.val (reweight (-β) Z) := by
  constructor
  · intro hf
    have hw := reweight_pred (-β) hz
    have he (a : NonnegPoint d) : pnorm P p (pt (reweight (-β) Z) a.val) ≤
        weightedNorm P p β Z := by
      rw [reweight_norm]
      exact le_iSup₂_of_le a.val a.property le_rfl
    have hm (a : NonnegPoint d) : MemLp (pt (reweight (-β) Z) a.val) (ENNReal.ofReal p) P :=
      (he a).trans_lt hf.lt_top
    let f := fun a => (hm a).toLp _
    have hb : Memℓp f ∞ := by
      refine memℓp_infty ⟨(weightedNorm P p β Z).toReal,?_⟩
      rintro _ ⟨a,rfl⟩
      simp only [f,Lp.norm_toLp]
      exact ENNReal.toReal_mono hf (he a)
    let F : UniformLp d P p := ⟨f,hb⟩
    have hv : IsVersion F (reweight (-β) Z) := fun a => (hm a).coeFn_toLp
    exact ⟨⟨F,_,hw,hv⟩,hv⟩
  · rintro ⟨F,hF⟩
    exact hF.norm.trans_ne eNorm_ne_top

theorem weightedSpace_onto (ξ : Noise d P) (β : ℝ) (F : predictableSpace ξ p) :
    ∃ Z, ξ.Predictable Z ∧ IsVersion F.val (reweight (-β) Z) ∧
      weightedNorm P p β Z = ‖F.val‖ₑ := by
  obtain ⟨Y,hy,hY⟩ := F.property
  have he : reweight (-β) (reweight β Y) = Y := by
    funext z
    simp only [reweight,neg_mul,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have h : IsVersion F.val (reweight (-β) (reweight β Y)) := he.symm ▸ hY
  exact ⟨_,reweight_pred _ hy,h,h.norm⟩

theorem IsVersion.add (h : IsVersion F (reweight (-β) Z))
    (g : IsVersion J (reweight (-β) Y)) :
    IsVersion (F+J) (reweight (-β) (Z+Y)) := by
  intro a
  refine (Lp.coeFn_add (F a) (J a)).trans ?_
  filter_upwards [h a,g a] with ω hω gω
  simp only [Pi.add_apply,hω,gω,pt,reweight,mul_add]

theorem IsVersion.smul (h : IsVersion F (reweight (-β) Z)) (c : ℝ) :
    IsVersion (c • F) (reweight (-β) (c • Z)) := by
  intro a
  refine (Lp.coeFn_smul c (F a)).trans ?_
  filter_upwards [h a] with ω hω
  simp only [Pi.smul_apply,smul_eq_mul,hω,pt,reweight,mul_left_comm c]

theorem IsVersion.distance (h : IsVersion F (reweight (-β) Z))
    (g : IsVersion J (reweight (-β) Y)) :
    weightedNorm P p β (Z-Y) = edist F J := by
  rw [eDist_eq_eNorm_sub]
  apply IsVersion.norm
  intro a
  refine (Lp.coeFn_sub (F a) (J a)).trans ?_
  filter_upwards [h a,g a] with ω hω gω
  simp only [Pi.sub_apply,hω,gω,pt,reweight,mul_sub]

end BJ2026
