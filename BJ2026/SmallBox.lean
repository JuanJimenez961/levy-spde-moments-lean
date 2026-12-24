module

public import BJ2026.Colors

/-!
# The heat threshold in one dimension and the wave threshold on a fixed box
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}

open scoped Topology

def PositiveBox.scale (D : PositiveBox d) (ht : 0 < t) : PositiveBox d :=
  ⟨fun i => t * D.a i,fun i => mul_pos ht (D.pos i)⟩

theorem PositiveBox.scale_mem (D : PositiveBox d) (ht : 0 < t) (x : Space d) :
    t • x ∈ (D.scale ht).region ↔ x ∈ D.region := by
  simp only [PositiveBox.region,mem_ofPred_eq,scale,PiLp.smul_apply,smul_eq_mul]
  exact forall_congr' fun i => by
    rw [mul_left_comm (2:ℝ) t,mul_le_mul_iff_right₀ ht,mul_le_mul_iff_right₀ ht]

theorem angular_dilate (ht : 0 < t) (x : Space d) : angular (t • x) = t * angular x := by
  rw [angular,angular,norm_smul,Real.norm_of_nonneg ht.le,mul_left_comm]

theorem green_dilate (ht : 0 < t) (x : Space d) :
    ENNReal.ofReal t ^ 2 * greenWeight 0 (t • x) = greenWeight 0 x := by
  rw [greenWeight,greenWeight,angular_dilate ht,zero_add,zero_add,mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow ht.le,
    ENNReal.mul_inv (by left; positivity) (by left; finiteness),
    ← mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

theorem CoordinateDecreasing.scale (hc : CoordinateDecreasing h) (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᵐ x ∂volume, symbolDensity h x ≤ symbolDensity h (t • x) := by
  obtain ⟨g,hg,hm⟩ := hc
  filter_upwards [hg,(Measure.quasiMeasurePreserving_smul volume ht.ne').ae hg] with x hx hy
  rw [hx,hy]
  refine hm (t • x) x (fun i => ?_)
  change |t*x i| ≤ |x i|
  rw [abs_mul,abs_of_pos ht]
  exact mul_le_of_le_one_left (abs_nonneg _) ht'

/-- In the unitary variable the one-dimensional change of variables
leaves a factor t⁻¹. -/
theorem upsilon_small {h : Space 1 → ℂ} (D : PositiveBox 1) (hm : Measurable h)
    (hc : CoordinateDecreasing h) (ht : 0 < t) (ht' : t ≤ 1) :
    upsilon h D 0 ≤ ENNReal.ofReal t * upsilon h (D.scale ht) 0 := by
  let f (x : Space 1) := greenWeight 0 x * symbolDensity h x
  have hf : Measurable f := (greenWeight_meas _).mul (symbolDensity_meas hm)
  change (∫⁻ x in D.region, f x) ≤ _ * (∫⁻ x in (D.scale ht).region, f x)
  rw [← lintegral_indicator D.meas,← lintegral_indicator (D.scale ht).meas,
    spatial_dilate (hf.indicator (D.scale ht).meas) ht,Nat.cast_one,ENNReal.rpow_one,
    ← mul_assoc,← sq,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hc.scale ht ht'] with x hx
  by_cases h : x ∈ D.region
  · rw [indicator_of_mem h,indicator_of_mem ((D.scale_mem ht x).mpr h)]
    unfold f
    rw [← mul_assoc,green_dilate ht]
    exact mul_le_mul_right hx _
  · rw [indicator_of_notMem h]
    exact zero_le

theorem heat_condition {G : Kernel ℝ (Space 1)} {h : Space 1 → ℂ} {c : ℝ≥0∞}
    (b : HeatSymbol G) (hm : Measurable h) (hc : CoordinateDecreasing h)
    (hn : ∀ x, x ≠ 0 → h x ≠ 0) (hp : c ≠ 0) : LowerCondition G h c := by
  let D := unitBox 1
  have he : 0 < c * upsilon h D 0 :=
    pos_iff_ne_zero.mpr (mul_ne_zero hp (upsilon_pos D (by decide) hm hn).ne')
  have h0 : Tendsto (fun n => ENNReal.ofReal (smallRate n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp smallRate_zero
  obtain ⟨n,hn',hn''⟩ := ((h0.eventually (gt_mem_nhds he)).and
    (smallRate_zero.eventually (gt_mem_nhds zero_lt_one))).exists
  have ht := smallRate_pos n
  refine ⟨D.scale ht,Or.inl ⟨b,?_⟩⟩
  have H := hn'.trans_le (mul_le_mul_right (upsilon_small D hm hc ht hn''.le) c)
  rw [mul_left_comm] at H
  by_contra! h
  exact H.not_ge (mul_le_of_le_one_right' h)

theorem wave_condition (b : WaveSymbol G) (hd : 0 < d) (hm : Measurable h)
    (hn : ∀ x, x ≠ 0 → h x ≠ 0) (c : ℝ≥0∞) : LowerCondition G h c :=
  ⟨unitBox d,Or.inr ⟨b,upsilon_pos _ hd hm hn⟩⟩

end BJ2026
