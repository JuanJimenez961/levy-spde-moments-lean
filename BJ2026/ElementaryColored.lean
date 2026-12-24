module

public import BJ2026.WhiteIntegral
public import BJ2026.PhysicalSeminorm

/-!
# The action of colored integration on elementary fields
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

variable {I J₀ B₀ : Ω → ℝ} {c : ℝ}
variable {W : ColoredFamily d Ω}

theorem IsColored.weighted_one (h : IsColored ξ κ W) (hw : ξ.White)
    (hk : Measurable κ) (hf : SpatialFinite κ) :
    IsWeighted ξ κ (fun _ => 1) W := by
  intro D
  have hc : color κ (D.weight (fun _ : ST d × Ω => (1:ℝ))) = testField (D.test κ) := by
    funext z
    rcases z with ⟨⟨r,w⟩,ω⟩
    simp [D.color_weight,spConv,NoiseSet.test,testField]
  refine ⟨hw,D.weight_domain (ordinary_cells ξ hk hf) (predictable_constant ξ 1),?_⟩
  rw [hc]
  exact h D

theorem NoiseSet.randomBlock_plus (D : NoiseSet d) (b : CellDomain ξ κ Z)
    (t : ℝ≥0) (hb : Measurable[ξ.F s] B₀) (hc : ∀ ω, |B₀ ω| ≤ c) :
    Plus P (spaceVolume d) κ (randomBlock s t D.region B₀ * Z) := by
  let R : LevyIntegration.Field d Ω := fun z => if (s:ℝ) < z.1.1 then B₀ z.2 else 0
  have hm : Measurable R := Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
    ((hb.mono (ξ.F.le _) le_rfl).comp measurable_snd) measurable_const
  have he : randomBlock s t D.region B₀ * Z = upTo t (D.weight Z) * R := by
    ext z
    have hs := s.coe_nonneg
    simp only [Pi.mul_apply,upTo,D.weight_apply,R,randomBlock,indicator,mem_ofPred_eq,mem_prod,mem_Ioc]
    split_ifs <;> simp [mul_comm] <;> grind
  rw [he]
  apply (D.weight_plus b t).mul_bounded hm (C := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  intro z
  simp only [R,Real.eNorm_eq_ofReal_abs]
  split
  · exact ENNReal.ofReal_le_ofReal (hc _)
  · simp

omit [MeasurableSpace Ω] in
theorem NoiseSet.randomBlock_color (D : NoiseSet d) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) (s t : ℝ≥0) (B₀ : Ω → ℝ) (z : ST d × Ω) :
    color κ (randomBlock s t D.region B₀ * Z) z =
      if z.1.1 ∈ Ioc (s:ℝ) (t:ℝ) then B₀ z.2 * color κ (D.weight Z) z else 0 := by
  by_cases ht : z.1.1 ∈ Ioc (s:ℝ) (t:ℝ)
  · rw [ite_eq_left ht,color,color,spatial,spatial,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ D.region <;> simp [randomBlock,ht,hy,D.weight_apply,mul_assoc]
  · rw [ite_eq_right ht]
    simp [color,spatial,randomBlock,indicator,show ¬ ((s:ℝ)<z.1.1 ∧ z.1.1 ≤ (t:ℝ)) from ht]

theorem IsWeighted.elementary (hW : IsWeighted ξ κ Z W) (D : NoiseSet d)
    (hst : s ≤ t) (hb : Measurable[ξ.F s] B₀) (hc : ∀ ω, |B₀ ω| ≤ c) :
    ξ.IsIntegralProcess (color κ (randomBlock s t D.region B₀ * Z))
      (fun u ω => B₀ ω * (W D (min u t) ω - W D (min u s) ω)) := by
  intro u
  let F := color κ (D.weight Z)
  let J := upTo (min u t) F - upTo (min u s) F
  have hp := (hW D).domain.transformed
  have hJ : ξ.Predictable J := (hp.upTo _).sub (hp.upTo _)
  have hi := ξ.linear (hp.upTo (min u t)) (hp.upTo (min u s))
    ((hW D).integral _) ((hW D).integral _)
  have h₁ : (s:ℝ) ≤ (t:ℝ) := hst
  have h₀ : ∀ z, z.1.1 ≤ (s:ℝ) → J z = 0 := by
    intro z hz
    simp only [J,Pi.sub_apply,upTo,indicator,mem_ofPred_eq,NNReal.coe_min,le_min_iff]
    split_ifs <;> grind
  have he : upTo u (color κ (randomBlock s t D.region B₀ * Z)) =
      fun z => B₀ z.2 * J z := by
    ext z
    have hs := s.coe_nonneg
    simp only [J,F,Pi.sub_apply,upTo,D.randomBlock_color,indicator,mem_ofPred_eq,mem_Ioc,
      NNReal.coe_min,le_min_iff]
    split_ifs <;> simp <;> grind
  rw [he]
  exact bounded_pullout hJ hi h₀ hb hc

theorem IsWeighted.elementary_completion (hW : IsWeighted ξ κ Z W)
    (b : CellDomain ξ κ Z) (hw : ξ.White) (hz : ξ.Predictable Z) (D : NoiseSet d)
    (hst : s ≤ t) (hb : Measurable[ξ.F s] B₀) (hc : ∀ ω, |B₀ ω| ≤ c) (u : ℝ≥0) :
    ⇑(b.integralAt hw hz u (b.ofPlus (randomBlock_predictable t D.meas hb)
      (D.randomBlock_plus b t hb hc))) =ᵐ[P]
      (fun ω => B₀ ω * (W D (min u t) ω - W D (min u s) ω)) := by
  have hi := (b.integralAt_ofPlus hw hz (randomBlock_predictable t D.meas hb)
    (D.randomBlock_plus b t hb hc) u).value
  rw [color_upTo] at hi
  exact tendstoInMeasure_ae_unique hi.2 (hW.elementary D hst hb hc u).2

theorem IsColored.elementary (hW : IsColored ξ κ W) (hw : ξ.White)
    (hk : Measurable κ) (hf : SpatialFinite κ) (D : NoiseSet d)
    (hst : s ≤ t) (hb : Measurable[ξ.F s] B₀) (hc : ∀ ω, |B₀ ω| ≤ c) :
    ξ.IsIntegralProcess (color κ (randomBlock s t D.region B₀))
      (fun u ω => B₀ ω * (W D (min u t) ω - W D (min u s) ω)) := by
  have he := (hW.weighted_one hw hk hf).elementary D hst hb hc
  rwa [show (fun _ : ST d × Ω => (1:ℝ)) = 1 from rfl,mul_one] at he

end BJ2026
