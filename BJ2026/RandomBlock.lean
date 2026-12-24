module

public import BJ2026.PoissonTail
public import BJ2026.PlusProduct

/-!
# The predictable block used in Remark 3
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ : Space d → ℝ} {D : Set (Space d)} {Y : Ω → ℝ} {r a b : ℝ≥0} {p : ℝ}

def randomBlock (a b : ℝ≥0) (D : Set (Space d)) (Y : Ω → ℝ) : LevyIntegration.Field d Ω :=
  fun z => (Ioc (a:ℝ) (b:ℝ) ×ˢ D).indicator (fun _ => Y z.2) z.1

theorem randomBlock_predictable (b : ℝ≥0) (hd : MeasurableSet D) (hy : Measurable[ξ.F a] Y) :
    ξ.Predictable (randomBlock a b D Y) := by
  let R : LevyIntegration.Field d Ω := fun z => if (a:ℝ) < z.1.1 then Y z.2 else 0
  have hr : ξ.Predictable R := by
    constructor
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
        ((hy.mono (ξ.F.le _) le_rfl).comp measurable_snd) measurable_const
    · exact (predictable_after hy).comp measurable_fst
  let B := Ioc (a:ℝ) (b:ℝ) ×ˢ D
  have hm : Measurable (B.indicator (fun _ => (1:ℝ))) :=
    measurable_const.indicator (measurableSet_Ioc.prod hd)
  have he : randomBlock a b D Y = deterministic (B.indicator (fun _ => 1)) * R := by
    funext z
    change B.indicator (fun _ => Y z.2) z.1 = B.indicator (fun _ => (1:ℝ)) z.1 * R z
    by_cases h : z.1 ∈ B
    · simp only [indicator_of_mem h,one_mul,R,ite_eq_left h.1.1]
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  rw [he]
  exact predictable_product (ξ.deterministic_predictable hm) hr

def blockEnergy (κ : Space d → ℝ) (D : Set (Space d)) :=
  ∫⁻ x in D, ∫⁻ y in D, auto κ (x-y)

theorem block_energy (κ : Space d → ℝ) (hd : MeasurableSet D)
    (a b : ℝ≥0) (hy : Measurable Y) :
    plusEnergy P (spaceVolume d) κ (randomBlock a b D Y) =
      moment P 2 Y * (blockEnergy κ D * ENNReal.ofReal ((b:ℝ)-a)) := by
  have et : dt (Ioc (a:ℝ) (b:ℝ)) = ENNReal.ofReal ((b:ℝ)-a) := by
    rw [dt,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr
      (show Ioc (a:ℝ) (b:ℝ) ⊆ Ioi 0 from fun s hs => a.prop.trans_lt hs.1),Real.volume_Ioc]
  have h (ω : Ω) (s : ℝ) :
      (∫⁻ x, ∫⁻ y, ‖randomBlock a b D Y ((s,x),ω)‖ₑ * ‖randomBlock a b D Y ((s,y),ω)‖ₑ *
        auto κ (x-y)) = (Ioc (a:ℝ) (b:ℝ)).indicator
          (fun _ => ‖Y ω‖ₑ ^ (2:ℝ) * blockEnergy κ D) s := by
    by_cases hs : s ∈ Ioc (a:ℝ) (b:ℝ)
    · rw [indicator_of_mem hs,blockEnergy,← lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le eNorm_ne_top),← lintegral_indicator hd]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx,← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le eNorm_ne_top),← lintegral_indicator hd]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ D <;> simp [randomBlock,hs,hx,hy,sq]
      simp [randomBlock,hs,hx]
    simp [randomBlock,hs]
  have em (ω : Ω) :
      (∫⁻ s, ∫⁻ x, ∫⁻ y, ‖randomBlock a b D Y ((s,x),ω)‖ₑ *
        ‖randomBlock a b D Y ((s,y),ω)‖ₑ * auto κ (x-y) ∂spaceVolume d s ∂spaceVolume d s ∂dt) =
        ‖Y ω‖ₑ ^ (2:ℝ) * (blockEnergy κ D * ENNReal.ofReal ((b:ℝ)-a)) := by
    simp only [spaceVolume,Kernel.const_apply]
    rw [lintegral_congr (h ω),lintegral_indicator measurableSet_Ioc,setLIntegral_const,et,mul_assoc]
  rw [plusEnergy,lintegral_congr em]
  exact lintegral_mul_const _ (hy.eNorm.pow_const _)

omit [MeasurableSpace Ω] in
theorem block_square (a b : ℝ≥0) (D : Set (Space d)) (Y : Ω → ℝ) :
    randomBlock a b D Y * randomBlock a b D Y = randomBlock a b D (fun ω => Y ω ^ 2) := by
  funext z
  by_cases hz : z.1 ∈ Ioc (a:ℝ) (b:ℝ) ×ˢ D <;> simp only [Pi.mul_apply,randomBlock] <;> simp [hz,sq]

theorem block_square_moment (P : Measure Ω) (Y : Ω → ℝ) :
    moment P 2 (fun ω => Y ω ^ 2) = moment P 4 Y := by
  refine lintegral_congr fun ω => ?_
  rw [eNorm_pow,← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

/-- The same predictable field serves as both H and Z. Its pointwise
second moments are bounded uniformly. Its square has infinite plus energy. -/
theorem MarkCell.product_counterexample (A : MarkCell ξ)
    (ht : ∀ z ∈ A.region, z.1.1 ≤ (a:ℝ)) (hp : ξ.intensity A.region ≠ 0) (hab : a < b)
    (hd : MeasurableSet D) (hk : Measurable κ)
    (h₀ : blockEnergy κ D ≠ 0) (hf : blockEnergy κ D ≠ ∞) :
    ∃ H : LevyIntegration.Field d Ω, ξ.Predictable H ∧ Plus P (spaceVolume d) κ H ∧
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ z : ST d, moment P 2 (fun ω => H (z,ω)) ≤ C) ∧
      ξ.Predictable (H*H) ∧ plusEnergy P (spaceVolume d) κ (H*H) = ∞ ∧
      ¬ Plus P (spaceVolume d) κ (H*H) := by
  let _ := ξ.isProbability
  obtain ⟨Y,hy,h₂,h₄⟩ := A.heavy_tail ht hp
  have hm := hy.mono (ξ.F.le _) le_rfl
  have hh := randomBlock_predictable b hd hy
  have hn := predictable_product hh hh
  have hx : plusEnergy P (spaceVolume d) κ
      (randomBlock a b D Y * randomBlock a b D Y) = ∞ := by
    rw [block_square,block_energy κ hd a b (hm.pow_const (2:ℕ)),block_square_moment,h₄]
    exact ENNReal.top_mul (mul_ne_zero h₀ (ENNReal.ofReal_ne_zero_iff.mpr
      (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab))))
  refine ⟨_,hh,Plus.ofEnergy hk hh.measurable ?_,⟨_,h₂,?_⟩,hn,hx,?_⟩
  · rw [block_energy κ hd a b hm]
    exact ENNReal.mul_ne_top h₂ (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top)
  · intro z
    refine lintegral_mono fun ω => ?_
    by_cases h : z ∈ Ioc (a:ℝ) (b:ℝ) ×ˢ D
    · simp only [randomBlock,indicator_of_mem h,le_refl]
    simp only [randomBlock,indicator_of_notMem h,eNorm_zero,ENNReal.zero_rpow_of_pos
      zero_lt_two,zero_le]
  · intro h
    rw [plusEnergy_eq _ hk hn.measurable] at hx
    exact h.finite hx

end BJ2026
