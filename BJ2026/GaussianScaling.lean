module

public import BJ2026.OrderedLift
public import BJ2026.WalshLimit

/-!
# Theorem 7.7. Scaling constant initial data and absorbing the coefficient in the color
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
    {G : Kernel ℝ (Space d)} {κ k : Space d → ℝ} {h : Space d → ℂ}
    {a : ST d} {θ η : ℝ} {f g : ST d → ℝ}

omit mΩ in
theorem lift_scale_field (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) (c : ℝ) : lift G κ (c • Z) = c • lift G κ Z := by
  funext z
  simp only [lift,liftIntegrand,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

omit mΩ in
theorem lift_scale_color (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) (c : ℝ) : lift G (c • κ) Z = c • lift G κ Z := by
  funext z
  simp only [lift,liftIntegrand,Pi.smul_apply,smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem GaussianWhite.walsh_smul (w : GaussianWhite d P)
    (hi : MemLp Z 2 ((base d).prod P)) (c : ℝ) :
    w.walsh (c • Z) = c • w.walsh Z := by
  rw [w.walsh_eq (hi.const_smul c),w.walsh_eq hi,MemLp.toLp_const_smul,map_smul]

variable [IsSFiniteKernel G]

theorem GaussianSolution.scale_initial (s : GaussianSolution w G κ η θ Z)
    (b : LinearData G κ) (c : ℝ) :
    GaussianSolution w G κ (c*η) θ (c • Z) := by
  let _ := w.probability
  refine ⟨s.pred.smul c,s.bound.scale c,fun a => ?_⟩
  have he : pt (w.convolution G κ (c • Z)) a =ᵐ[P] c • pt (w.convolution G κ Z) a := by
    change ⇑(w.walsh (lift (lag G a) κ (c • Z))) =ᵐ[P] c • ⇑(w.walsh (lift (lag G a) κ Z))
    rw [lift_scale_field,w.walsh_smul (lag_plus b s.pred s.bound a).memLp]
    exact Lp.coeFn_smul _ _
  filter_upwards [s.eq a,he] with ω hω hv
  change c * pt Z a ω = _
  rw [hω,hv,Pi.smul_apply,smul_eq_mul]
  ring

theorem GaussianSolution.unit_data (s : GaussianSolution w G κ η θ Z)
    (u : GaussianSolution w G κ 1 θ Y) (b : KernelData G κ) (a : ST d) :
    pt Z a =ᵐ[P] η • pt Y a := by
  obtain ⟨_,_,_,eq⟩ := gaussian_exists_unique w b η θ
  have v := u.scale_initial b.toLinearData η
  rw [mul_one] at v
  exact (eq _ s a).trans (eq _ v a).symm

theorem gaussian_absorb_coefficient (b : LinearData G κ) :
    GaussianSolution w G κ η θ Z ↔ GaussianSolution w G (θ • κ) η 1 Z := by
  have he (hz : w.clock.Predictable Z) (hb : BoundedP P 2 Z) (a : ST d) :
      pt (w.convolution G (θ • κ) Z) a =ᵐ[P] θ • pt (w.convolution G κ Z) a := by
    change ⇑(w.walsh (lift (lag G a) (θ • κ) Z)) =ᵐ[P] θ • ⇑(w.walsh (lift (lag G a) κ Z))
    rw [lift_scale_color,w.walsh_smul (lag_plus b hz hb a).memLp]
    exact Lp.coeFn_smul _ _
  constructor <;> intro s <;> refine ⟨s.pred,s.bound,fun a => ?_⟩ <;>
    filter_upwards [s.eq a,he s.pred s.bound a] with ω hω hv <;>
    rw [hω,hv,Pi.smul_apply,smul_eq_mul] <;> ring

end BJ2026
