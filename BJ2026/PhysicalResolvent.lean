module

public import BJ2026.Resolvent

/-!
# Equation (6.5). The Laplace transform of the physical two-point recursion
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

variable {A : ℝ → Space d → ℝ≥0∞}

def physicalResolvent (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (β : ℝ)
    (F : Space d → ℝ≥0∞) (r : Space d) :=
  laplace dt β (fun t => spatialStep (G t) κ F r)

def timeTransform (β : ℝ) (A : ℝ → Space d → ℝ≥0∞) (r : Space d) :=
  laplace dt β (fun s => A s r)

theorem timeTransform_meas (ha : Measurable (Function.uncurry A)) :
    Measurable (timeTransform β A) :=
  (((expo_meas _).comp measurable_snd).mul (ha.comp measurable_swap)).lintegral_prod_right'

theorem spatialStep_laplace [SFinite μ] (hk : Measurable κ)
    (ha : Measurable (Function.uncurry A)) (β : ℝ) (r : Space d) :
    laplace dt β (fun s => spatialStep μ κ (A s) r) =
      spatialStep μ κ (timeTransform β A) r := by
  let B (s : ℝ) (p : Space d × Space d) := A s (gap r p) * auto κ (gap r p)
  have hm : Measurable (Function.uncurry B) :=
    (ha.comp (measurable_fst.prodMk ((gap_meas r).comp measurable_snd))).mul
      ((auto_meas hk).comp ((gap_meas r).comp measurable_snd))
  have hs (s : ℝ) : Measurable (A s) := ha.comp measurable_prodMk_left
  simp_rw [fun s => spatialStep_prod (μ := μ) hk (hs s)]
  rw [laplace_integral (B := B) hm,spatialStep_prod hk (timeTransform_meas ha)]
  exact lintegral_congr fun p => laplace_mul β (ha.comp measurable_prodMk_right) _

theorem laplace_swap {B : ℝ → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry B)) (β : ℝ) :
    laplace dt β (fun s => laplace dt β (B s)) =
      laplace dt β (fun t => laplace dt β (fun s => B s t)) := by
  have h (s : ℝ) : Measurable (fun t => expo (-β) t * B s t) :=
    (expo_meas _).mul (hm.comp measurable_prodMk_left)
  have g (t : ℝ) : Measurable (fun s => expo (-β) s * B s t) :=
    (expo_meas _).mul (hm.comp measurable_prodMk_right)
  unfold laplace
  simp_rw [fun s => (lintegral_const_mul (μ := dt) (expo (-β) s) (h s)).symm,
    fun t => (lintegral_const_mul (μ := dt) (expo (-β) t) (g t)).symm]
  rw [lintegral_lintegral_swap (f := fun s t => expo (-β) s * (expo (-β) t * B s t))
    (((expo_meas _).comp measurable_fst).mul (((expo_meas _).comp measurable_snd).mul
      hm)).aemeasurable]
  exact lintegral_congr fun t => lintegral_congr fun s => mul_left_comm _ _ _

variable [IsSFiniteKernel G]

theorem physicalResolvent_meas (hk : Measurable κ) (hf : Measurable F) :
    Measurable (physicalResolvent G κ β F) :=
  timeTransform_meas (spatialStep_meas (G := G) hk (A := fun _ => F)
    (hf.comp measurable_snd) measurable_fst (measurable_const (a := 0)) measurable_snd)

theorem timeTransform_propagate (hk : Measurable κ)
    (ha : Measurable (Function.uncurry A)) (β : ℝ) :
    timeTransform β (propagate G κ A) = physicalResolvent G κ β (timeTransform β A) := by
  funext r
  let B (s t : ℝ) := spatialStep (G t) κ (A s) r
  have hm : Measurable (Function.uncurry B) :=
    spatialStep_meas hk ha measurable_snd measurable_fst measurable_const
  change laplace dt β (fun t => ∫⁻ s, B s (t-s) ∂during t) = _
  rw [time_triangle hm,laplace_swap hm]
  exact congrArg (laplace dt β) (funext fun _ => spatialStep_laplace hk ha β r)

theorem physicalResolvent_scale (hk : Measurable κ) (hf : Measurable F)
    (c : ℝ≥0∞) (β : ℝ) :
    physicalResolvent G κ β (fun u => c * F u) =
      fun r => c * physicalResolvent G κ β F r := by
  funext r
  have hm : Measurable (fun t => spatialStep (G t) κ F r) :=
    spatialStep_meas hk (A := fun _ => F) (hf.comp measurable_snd)
      measurable_id (measurable_const (a := 0)) measurable_const
  rw [physicalResolvent,physicalResolvent,← laplace_const_mul β hm]
  refine congrArg (laplace dt β) (funext fun t => ?_)
  rw [spatialStep_prod hk (show Measurable (fun u => c * F u) from measurable_const.mul hf),spatialStep_prod hk hf,
    ← lintegral_const_mul c (show Measurable (fun p => F (gap r p) * auto κ (gap r p))
      from (hf.mul (auto_meas hk)).comp (gap_meas r))]
  exact lintegral_congr fun _ => mul_assoc _ _ _

theorem physical_iterate_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hk : Measurable κ) (β : ℝ) (n : ℕ) :
    Measurable ((physicalResolvent G κ β)^[n] (fun _ => 1)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact physicalResolvent_meas hk ih

theorem laplace_iteratePair (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hk : Measurable κ) (hβ : 0 < β) (n : ℕ) :
    timeTransform β (iteratePair G κ n) =
      fun r => (ENNReal.ofReal β)⁻¹ * ((physicalResolvent G κ β)^[n] (fun _ => 1)) r := by
  induction n with
  | zero =>
    funext r
    simp only [timeTransform,laplace,iteratePair,Function.iterate_zero,Function.id_def,mul_one]
    exact laplace_one hβ
  | succ n ih =>
    rw [iteratePair,timeTransform_propagate hk (iteratePair_meas G hk n),ih,
      physicalResolvent_scale hk (physical_iterate_meas G hk β n),Function.iterate_succ_apply']

theorem laplace_pairSum (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hk : Measurable κ)
    (hβ : 0 < β) (C c : ℝ≥0∞) (n : ℕ) (r : Space d) :
    timeTransform β (pairSum G κ C c n) r =
      C * (ENNReal.ofReal β)⁻¹ * ∑ j ∈ Finset.range (n+1),
        c^j * ((physicalResolvent G κ β)^[j] (fun _ => 1)) r := by
  have hm (j : ℕ) : Measurable (fun t => iteratePair G κ j t r) :=
    (iteratePair_meas G hk j).comp measurable_prodMk_right
  simp only [timeTransform,pairSum,laplace,Finset.mul_sum]
  rw [lintegral_finsetSum _ (f := fun j t => expo (-β) t * (C * c^j * iteratePair G κ j t r))
    (fun j _ => (expo_meas _).mul (measurable_const.mul (hm j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  change laplace dt β (fun t => C * c^j * iteratePair G κ j t r) = _
  rw [laplace_const_mul β (hm j)]
  change C * c^j * timeTransform β (iteratePair G κ j) r = _
  rw [laplace_iteratePair G hk hβ]
  ring

theorem Qterm_physical (a : SpectralPair κ h) (br : ∀ t, 0 < t → RapidMeasure (G t))
    (hn : ∀ v, 0 ≤ κ v) (hJ : LocMoment G κ 2) (hβ : 0 < β) (n : ℕ) :
    ((physicalResolvent G κ β)^[n] (fun _ => 1)) 0 = Qterm G h β n := by
  have he : Jterm G h n = fun t => iteratePair G κ n t 0 :=
    funext fun t => (iterate_representation a br hn hJ n t).mass
  have hl := laplace_Jterm (G := G) a.symbol.1 hβ n
  rw [he] at hl
  change timeTransform β (iteratePair G κ n) 0 = _ at hl
  rw [laplace_iteratePair G a.kernel.1 hβ] at hl
  exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr hβ).ne')).mp hl

end BJ2026
