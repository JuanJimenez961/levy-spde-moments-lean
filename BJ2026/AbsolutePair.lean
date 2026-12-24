module

public import BJ2026.PhysicalResolvent
public import BJ2026.Lower
public import BJ2026.Stationarity

/-!
# Equation (6.6). Iteration at a general separation for the absolute two-point function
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


variable {x : Space d} {h : Space d → ℂ} {l : ℝ} [IsSFiniteKernel G]

variable {r y : Space d}

def absolutePair (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (t : ℝ) (x y : Space d) :=
  ∫⁻ ω, ‖Z ((t,x),ω) * Z ((t,y),ω)‖ₑ ∂P

def absoluteProfile (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (t : ℝ) (x : Space d) :=
  absolutePair P Z t x 0

theorem absoluteProfile_meas [SFinite P] (hz : Measurable Z) :
    Measurable (Function.uncurry (absoluteProfile P Z)) :=
  (hz.mul (hz.comp ((measurable_fst.fst.prodMk measurable_const).prodMk
    measurable_snd))).eNorm.lintegral_prod_right'

theorem absoluteProfile_zero (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (t : ℝ) :
    absoluteProfile P Z t 0 = moment P 2 (pt Z (t,0)) := by
  simp only [absoluteProfile,absolutePair,moment,pt,eNorm_mul,ENNReal.rpow_two,sq]

theorem absoluteProfile_shift (he : ∀ v, Equivariant ξ v Z) (t : ℝ) (x y : Space d) :
    absolutePair P Z t x y = absoluteProfile P Z t (x-y) := by
  have hh := (((he (-y) (t,x)).mul (he (-y) (t,y))).law.comp
    (show Measurable (fun x : ℝ => ‖x‖ₑ) from measurable_id.eNorm)).lintegral_eq
  simpa only [absoluteProfile,absolutePair,Function.comp_def,id_eq,Pi.mul_apply,pt,move,
    sub_eq_add_neg,add_neg_cancel] using hh

theorem expPair_le_absolute (P : Measure Ω) (Z : LevyIntegration.Field d Ω)
    (t : ℝ) (x y : Space d) : expPair P Z t x y ≤ absolutePair P Z t x y := by
  unfold expPair twoPoint absolutePair
  refine le_trans ?_ (eNorm_integral_le_lintegral_eNorm _)
  rw [← ofReal_norm,Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem Dominates.absolute (h : Dominates e.σ l) (hz : Regular ξ Z) (t : ℝ) (x y : Space d) :
    ‖l‖ₑ^2 * absolutePair P Z t x y ≤ expPair P (e.σ ∘ Z) t x y := by
  rw [expPair,twoPoint,ofReal_integral_eq_lintegral_ofReal
    ((hz.comp e.noiseLip).pair_int t x y) (ae_of_all _ fun ω =>
      mul_nonneg (h.nonneg _) (h.nonneg _)),absolutePair,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  refine lintegral_mono fun ω => ?_
  have hl := h.1
  simp only [Function.comp_apply,← ofReal_norm,Real.norm_eq_abs,abs_mul,
    abs_of_pos hl,← ENNReal.ofReal_pow hl.le,← ENNReal.ofReal_mul (sq_nonneg l)]
  apply ENNReal.ofReal_le_ofReal
  rw [sq,mul_mul_mul_comm]
  exact mul_le_mul (h.2 _) (h.2 _) (by positivity) (h.nonneg _)

theorem Mild.absolute_compare (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (h : Dominates e.σ l) (t : ℝ) (r : Space d) :
    ‖e.η‖ₑ^2 + ξ.variance * ‖l‖ₑ^2 * propagate G κ (absoluteProfile P Z) t r ≤
      absoluteProfile P Z t r := by
  let _ := ξ.isProbability
  have hz := s.regular hu hw b
  have ha := absoluteProfile_meas (P := P) s.pred.measurable
  have he := pairIntegral_lag (G := G) (A := absoluteProfile P Z) b.meas
    (fun _ => ha.comp measurable_prodMk_left) t r 0
  rw [sub_zero] at he
  refine le_trans ?_ (expPair_le_absolute P Z t r 0)
  rw [(s.equation.pair hw b.toLinearData hn hz hb (h.positive P Z) t r 0).2,← he,mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  unfold pairIntegral
  have hc : ‖l‖ₑ^2 ≠ ∞ := ENNReal.pow_ne_top eNorm_ne_top
  simp_rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun u => lintegral_mono fun x => lintegral_mono fun y => ?_
  rw [← mul_assoc,← absoluteProfile_shift (s.equivariant hw b hu)]
  exact mul_le_mul_left (h.absolute hz u x y) _

theorem Mild.absolute_lower (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (h : Dominates e.σ l) (hβ : 0 < β) (r : Space d) :
    ‖e.η‖ₑ^2 * (ENNReal.ofReal β)⁻¹ + ξ.variance * ‖l‖ₑ^2 *
      physicalResolvent G κ β (timeTransform β (absoluteProfile P Z)) r ≤
        timeTransform β (absoluteProfile P Z) r := by
  let _ := ξ.isProbability
  have hm := absoluteProfile_meas (P := P) s.pred.measurable
  have hg : Measurable (fun t => propagate G κ (absoluteProfile P Z) t r) :=
    (propagate_meas b.meas hm).comp measurable_prodMk_right
  rw [← timeTransform_propagate b.meas hm,timeTransform,timeTransform,
    ← laplace_const_mul β hg,laplace,laplace,← laplace_one hβ,
    mul_comm (‖e.η‖ₑ^2),← lintegral_mul_const _ (expo_meas _),
    ← lintegral_add_left (show Measurable (fun t => expo (-β) t * ‖e.η‖ₑ^2) from
      (expo_meas _).mul measurable_const)]
  refine lintegral_mono fun t => ?_
  rw [← mul_add]
  exact mul_le_mul_right (s.absolute_compare hu hw b hn hb h t r) _

theorem Mild.absolute_iterate (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (h : Dominates e.σ l) (hβ : 0 < β) (n : ℕ) (r : Space d) :
    ‖e.η‖ₑ^2 * (ENNReal.ofReal β)⁻¹ * (∑ j ∈ Finset.range (n+1),
      (ξ.variance * ‖l‖ₑ^2)^j * ((physicalResolvent G κ β)^[j] (fun _ => 1)) r) ≤
        timeTransform β (absoluteProfile P Z) r := by
  rw [← laplace_pairSum G b.meas hβ]
  refine lintegral_mono fun t => mul_le_mul_right ?_ _
  have hl := s.compare hu hw b hn hb h n t r 0
  rw [sub_zero] at hl
  exact hl.trans (expPair_le_absolute P Z t r 0)

theorem Mild.box_series (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (hl : Dominates e.σ l) (hd : CoordinateDecreasing h)
    (hβ : 0 < β) (B : PositiveBox d) :
    ‖e.η‖ₑ^2 * (ENNReal.ofReal β)⁻¹ *
      (∑' n : ℕ, (ξ.variance * ‖l‖ₑ^2 * boxIntegral G h B β)^n) ≤
        timeTransform β (absoluteProfile P Z) 0 := by
  have hf : laplace dt β (momentSeries G h (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2)) ≤
      timeTransform β (absoluteProfile P Z) 0 := by
    refine lintegral_mono fun t => mul_le_mul_right ?_ _
    simp only [absoluteProfile_zero]
    exact nonlinear_second s hu hw b a br hn hb hl t 0
  rw [laplace_series a.symbol.1 hβ] at hf
  refine le_trans (mul_le_mul_right (tsum_le_tsum fun n => ?_) _) hf
  rw [mul_pow]
  exact mul_le_mul_right (Qterm_box a.symbol.1 hd B β n) _

end BJ2026
