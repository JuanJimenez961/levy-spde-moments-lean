module

public import BJ2026.CompoundMoments
public import BJ2026.MarkSpace

/-!
# Exponential integrability on finite-intensity windows of small jumps
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {A : Set (Marks d)} {f : Marks d → ℝ} {I : Ω → ℝ} {p c : ℝ}
open scoped Topology

def realTilt (c x : ℝ) := ENNReal.ofReal (Real.exp (c*x))

theorem realTilt_continuous (c : ℝ) : Continuous (realTilt c) :=
  ENNReal.continuous_ofReal.comp ((continuous_const (y := c)).mul continuous_id).rexp

theorem realTilt_add (c x y : ℝ) : realTilt c (x+y) = realTilt c x * realTilt c y := by
  rw [realTilt,realTilt,realTilt,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem rawOn_tilt (ξ : Noise d P) (hA : MeasurableSet A) (ha : ξ.intensity A ≠ ∞)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (hi : ∀ᵐ ω ∂P, IntegrableOn f A (ξ.N ω)) (hm : AEMeasurable (rawOn ξ A f) P) (c : ℝ) :
    (∫⁻ ω, realTilt c (rawOn ξ A f ω) ∂P) =
      ENNReal.ofReal (Real.exp (∫ z in A, Real.exp (c*f z) - 1 ∂ξ.intensity)) := by
  have h := (realTilt_continuous c).measurable
  let _ : IsFiniteMeasure (ξ.intensity.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ha⟩
  have he : IntegrableOn (fun z => Real.exp (c*f z)) A ξ.intensity := by
    refine (integrableOn_const (C := Real.exp |c|) ha).mono'
      ((measurable_const.mul hf).exp.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb z))
  have eq : (∫⁻ x, realTilt c x ∂(ξ.intensity.restrict A).map f) =
      ENNReal.ofReal (∫ z in A, Real.exp (c*f z) ∂ξ.intensity) := by
    rw [lintegral_map h hf,ofReal_integral_eq_lintegral_ofReal he
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rfl
  rw [← lintegral_map' h.aemeasurable hm,rawOn_law ξ hA ha hf hi hm,compoundLaw_product h
    (by simp [realTilt]) (realTilt_add c) (eq.trans_ne ENNReal.ofReal_ne_top),
    eq,ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le)),
    integral_sub he (integrableOn_const ha),integral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.map_apply hf MeasurableSet.univ,preimage_univ,measureReal_def]

private def tiltConstant (c : ℝ) := (Real.exp |c| + 1 + |c|)*c^2

private theorem tilt_control (c x : ℝ) (hx : |x| ≤ 1) :
    Real.exp (c*x) - 1 - c*x ≤ tiltConstant c * x^2 := by
  let C := Real.exp |c| + 1 + |c|
  have hc : 1 ≤ C := by unfold C; linarith [Real.exp_pos |c|,abs_nonneg c]
  have e : tiltConstant c * x^2 = C*(c*x)^2 := by unfold tiltConstant C; ring
  rw [e]
  rcases le_total |c*x| 1 with h|h
  · exact ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)).trans
      (le_mul_of_one_le_left (sq_nonneg _) hc)
  have h' : |c*x| ≤ |c| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h₂ : 1 ≤ (c*x)^2 := by rw [← sq_abs]; exact one_le_pow₀ h
  apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hc) h₂)
  unfold C
  linarith [Real.exp_le_exp.mpr ((le_abs_self _).trans h'),neg_le_abs (c*x)]

private theorem centered_tilt_bound (ξ : Noise d P) (hA : MeasurableSet A)
    (ha : ξ.intensity A ≠ ∞) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (h₂ : MemLp f 2 ξ.intensity) (hi : ∀ᵐ ω ∂P, IntegrableOn f A (ξ.N ω))
    (hm : AEMeasurable (rawOn ξ A f) P) (c : ℝ) :
    (∫⁻ ω, realTilt c (rawOn ξ A f ω - ∫ z in A, f z ∂ξ.intensity) ∂P) ≤
      ENNReal.ofReal (Real.exp (tiltConstant c * ∫ z, f z ^ 2 ∂ξ.intensity)) := by
  have hfin : IntegrableOn f A ξ.intensity :=
    (integrableOn_const (C := (1:ℝ)) ha).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z))
  have ht : 0 ≤ tiltConstant c := by unfold tiltConstant; positivity
  simp_rw [sub_eq_add_neg,realTilt_add]
  rw [lintegral_mul_const' _ _ (show realTilt c (-(∫ z in A, f z ∂ξ.intensity)) ≠ ∞ from
    ENNReal.ofReal_ne_top),rawOn_tilt ξ hA ha hf hb hi hm,
    realTilt,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,mul_neg,← sub_eq_add_neg]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h₁ : IntegrableOn (fun z => Real.exp (c*f z) - 1) A ξ.intensity := by
    refine (integrableOn_const (C := Real.exp |c| + 1) ha).mono'
      (((measurable_const.mul hf).exp.sub measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    apply (norm_sub_le _ _).trans
    rw [norm_one,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb z)))) le_rfl
  rw [← integral_const_mul,← integral_sub h₁ (hfin.const_mul _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := A)
    h₂.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)) ht)
  rw [← integral_const_mul]
  exact integral_mono (h₁.sub (hfin.const_mul _)) (h₂.integrable_sq.integrableOn.const_mul _)
    (fun z => tilt_control _ _ (hb _))

/-- Both signs of the exponential moment for a square-integrable compensated
integrand taking values in the unit interval in absolute value. -/
theorem small_jump_exponential (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (h₂ : MemLp f 2 ξ.intensity) (hp : ξ.RealPredictable (fun _ => f))
    (hi : ξ.CompensatedL2 (fun _ => f) I) (c : ℝ) :
    (∫⁻ ω, realTilt c (I ω) ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  let R : MarkField d Ω := fun _ => f
  let Z (n : ℕ) := ξ.centered (retain R n)
  let K := ENNReal.ofReal (Real.exp (tiltConstant c * ∫ z, f z ^ 2 ∂ξ.intensity))
  have he := (moment_two_iff hf.aemeasurable).mpr h₂
  have hfin : (∫⁻ ω, ∫⁻ z, ‖R ω z‖ₑ ^ (2 : ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
    simpa only [R,moment,lintegral_const,measure_univ,mul_one] using he
  have hj (n : ℕ) := retain_first_finite (by norm_num : (1:ℝ) ≤ 2) n hfin
  have hm (n) : AEMeasurable (Z n) P := ξ.centered_aemeasurable (hp.truncate n) (hj n)
  have hu (n) : (∫⁻ ω, realTilt c (Z n ω) ∂P) ≤ K := by
    have hA := activeMarks_measurable hf n
    have ha : ξ.intensity (activeMarks f n) ≠ ∞ :=
      activeMarks_finite hf (ne_top_of_le_ne_top he (lintegral_mono fun _ =>
        ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num))) n
    have hr (ω : Ω) : retain R n ω = (activeMarks f n).indicator f := by
      funext z
      simp [activeMarks,indicator,retain,R,above]
    have hl := (hp.truncate n).integrable_sample (hj n)
    have hw : ∀ᵐ ω ∂P, IntegrableOn f (activeMarks f n) (ξ.N ω) := by
      filter_upwards [hl] with ω hω
      rw [← integrable_indicator_iff hA,← hr ω]
      exact hω
    have hs : AEMeasurable (rawOn ξ (activeMarks f n) f) P := by
      refine ((hp.truncate n).sample_meas hl).congr ?_
      filter_upwards with ω
      change (∫ a, retain R n ω a ∂ξ.N ω) = _
      rw [hr,integral_indicator hA]
      rfl
    have e (ω) : Z n ω = rawOn ξ (activeMarks f n) f ω -
        ∫ z in activeMarks f n, f z ∂ξ.intensity := by
      unfold Z centered
      rw [hr,integral_indicator hA,integral_indicator hA]
      rfl
    simp_rw [e]
    exact centered_tilt_bound ξ hA ha hf hb h₂ hw hs c
  obtain ⟨j,_,ht⟩ := (hi.converges hp hfin).exists_seq_tendsto_ae
  let G (i : ℕ) (ω) := realTilt c (Z (j i) ω)
  have hg (i) : AEMeasurable (G i) P :=
    (realTilt_continuous c).measurable.comp_aemeasurable (hm _)
  apply ne_top_of_le_ne_top (show K ≠ ∞ from ENNReal.ofReal_ne_top)
  calc
    _ = ∫⁻ ω, liminf (fun i => G i ω) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [ht] with ω hω
      exact (((realTilt_continuous c).tendsto _).comp hω).liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ ω, G i ω ∂P) atTop := lintegral_liminf_le' hg
    _ ≤ K := liminf_le_of_frequently_le (Eventually.of_forall fun i => hu (j i)).frequently

theorem moment_of_two_tilts (hp : 0 < p) (hi : AEMeasurable I P)
    (h : ∀ c, (∫⁻ ω, realTilt c (I ω) ∂P) ≠ ∞) : moment P p I ≠ ∞ := by
  have e (x : ℝ) : ‖x‖ₑ^p ≤ realTilt p x + realTilt (-p) x := by
    have he : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    apply (ENNReal.rpow_le_rpow ((Real.eNorm_eq_ofReal_abs x).trans_le
      (ENNReal.ofReal_le_ofReal he)) hp.le).trans
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le,← Real.exp_mul]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,mul_comm]
      exact le_self_add
    · rw [abs_of_nonpos h,show -x*p=-p*x by ring]
      exact le_add_self
  apply ne_top_of_le_ne_top _ (lintegral_mono fun ω => e (I ω))
  rw [lintegral_add_left' (show AEMeasurable (fun ω => realTilt p (I ω)) P from
    (realTilt_continuous p).measurable.comp_aemeasurable hi)]
  exact ENNReal.add_ne_top.mpr ⟨h _,h _⟩

end BJ2026
