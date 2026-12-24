module

public import BJ2026.TestStationary
public import BJ2026.Natural
public import BJ2026.ShiftNoise

/-!
# Finite windows for the jumps of the white Lévy basis
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : Space d → ℝ} {X Y : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {r : ℝ}
  {D E : NoiseSet d} {N : Measure (Mark d)} {U V : Set ℝ} {k n T j : ℕ}
  {x : ℝ≥0 → ℝ} {ε δ c : ℝ} {L : NoiseSet d → ℝ≥0 → Ω → ℝ}

theorem Box.clear_eventually (B : Box ξ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ j < B.size n, ξ.N ω (B.bin n j) ≤ 1 := by
  have hs : ∑' n, P (B.collision n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum B.collision_bound)
    have h (n : ℕ) :
        ENNReal.ofReal (B.T * B.rate^2 * mesh n) =
          ENNReal.ofReal (B.T * B.rate^2) * (2⁻¹:ℝ≥0∞)^n := by
      rw [ENNReal.ofReal_mul (by positivity),mesh,ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    simp_rw [h]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by simp [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two])
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with n hn
  exact fun j hj => le_of_not_gt (fun h => hn (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩))

namespace NoiseSet

def unitTest (D : NoiseSet d) : Space d → ℝ := D.region.indicator 1

theorem unit_meas (D : NoiseSet d) : Measurable D.unitTest :=
  measurable_one.indicator D.meas

theorem unit_mem (D : NoiseSet d) : MemLp D.unitTest 2 volume :=
  memLp_indicator_const _ D.meas.nullMeasurableSet 1 (Or.inr D.bound.measure_lt_top.ne)

def jumpBox (D : NoiseSet d) (ξ : Noise d P) (T k : ℕ) : Box ξ :=
  ⟨T,D.region,activeMarks id k,D.meas,activeMarks_measurable measurable_id k,
    D.bound.measure_lt_top.ne,activeMarks_finite measurable_id ξ.levy k⟩

def slab (D : NoiseSet d) (t : ℝ≥0) : Set (ST d) := Ioc 0 (t:ℝ) ×ˢ D.region

theorem slab_meas (D : NoiseSet d) (t : ℝ≥0) : MeasurableSet (D.slab t) :=
  measurableSet_Ioc.prod D.meas

theorem slab_vol (D : NoiseSet d) (t : ℝ≥0) :
    (base d).real (D.slab t) = t * volume.real D.region := by
  rw [measureReal_def,slab,base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_Ioc,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal t.coe_nonneg]
  rfl

omit [MeasurableSpace Ω] in
theorem unit_upTo (D : NoiseSet d) (t : ℝ≥0) (ω : Ω) (a : ST d) :
    upTo t (testField D.unitTest) (a,ω) = (D.slab t).indicator 1 a := by
  simp only [upTo,testField,unitTest,slab,indicator,mem_ofPred,mem_prod,mem_Ioc,Pi.one_apply]
  split_ifs <;> grind

theorem unit_above (D : NoiseSet d) (ξ : Noise d P) (T k : ℕ) (t : ℝ≥0) (ω : Ω) :
    (fun a : Mark d => above k (upTo t (testField D.unitTest) (a.1,ω) * a.2)) =
      ((D.jumpBox ξ T k).cell 0 t).indicator Prod.snd := by
  ext a
  rw [D.unit_upTo]
  by_cases h : a.1 ∈ D.slab t
  · rw [indicator_of_mem h,Pi.one_apply,one_mul]
    simp only [above,Box.cell,jumpBox,NNReal.coe_zero,
      indicator,mem_prod,activeMarks,mem_ofPred_eq,id_eq]
    simp only [slab,mem_prod] at h
    simp [h]
  · have hh : a ∉ (D.jumpBox ξ T k).cell 0 t := fun he => h he.1
    simp [indicator_of_notMem h,indicator_of_notMem hh,above]

def cutoffSlope (D : NoiseSet d) (ξ : Noise d P) (k : ℕ) :=
  volume.real D.region * (ξ.drift 1 - ∫ z in activeMarks id k, χ z ∂ξ.ν)

theorem unit_approx (D : NoiseSet d) (ξ : Noise d P) (T k : ℕ) (t : ℝ≥0) (ω : Ω) :
    ξ.approx (upTo t (testField D.unitTest)) k ω = D.cutoffSlope ξ k * t +
      ∫ a in (D.jumpBox ξ T k).cell 0 t, a.2 ∂ξ.N ω := by
  let _ := ξ.sigmaFinite
  let B := D.jumpBox ξ T k
  have hd : (fun a => ξ.drift (upTo t (testField D.unitTest) (a,ω))) =
      (D.slab t).indicator (fun _ => ξ.drift 1) := by
    ext a
    rw [D.unit_upTo]
    by_cases h : a ∈ D.slab t <;> simp [h,Noise.drift,χ]
  have hc : (fun a : Mark d => χ (above k (upTo t (testField D.unitTest) (a.1,ω) * a.2))) =
      (B.cell 0 t).indicator (fun a => (1:ℝ) * χ a.2) := by
    ext a
    rw [congrFun (D.unit_above ξ T k t ω) a]
    by_cases h : a ∈ B.cell 0 t <;> simp [← show B = D.jumpBox ξ T k from rfl,h,χ]
  rw [Noise.approx,hd,integral_indicator (D.slab_meas _),setIntegral_const,D.slab_vol,
    smul_eq_mul,D.unit_above ξ T k t ω,integral_indicator (B.measurable _ _),hc,
    integral_indicator (B.measurable _ _),intensity,
    show B.cell 0 t = D.slab t ×ˢ activeMarks id k from rfl,
    setIntegral_prod_mul (fun _ => (1:ℝ)) χ,setIntegral_const,D.slab_vol,smul_eq_mul,cutoffSlope]
  change _ = _ + ∫ a in D.slab t ×ˢ activeMarks id k, a.2 ∂ξ.N ω
  ring

end NoiseSet

end BJ2026
