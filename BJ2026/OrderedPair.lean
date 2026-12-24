module

public import BJ2026.AndersonChaos
public import BJ2026.SimplexProduct

/-!
# The variance factor in a single ordered Poisson coefficient
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}
variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [SigmaFinite Q]
    {Y : LevyIntegration.Field d A} {h : Space d → ℂ} {x y : Space d} {t β : ℝ}

theorem variance_integral (ξ : Noise d P) : (∫ z, z^2 ∂ξ.ν) = ξ.variance.toReal := by
  rw [Noise.variance,← integral_toReal (show Measurable (fun z : ℝ => ‖z‖ₑ ^ (2:ℝ)) from
      measurable_id.eNorm.pow_const _).aemeasurable
    (ae_of_all _ fun _ => (ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le eNorm_ne_top).lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [ENNReal.rpow_two,← ofReal_sq,ENNReal.toReal_ofReal (sq_nonneg _)])

variable [IsSFiniteKernel G]

theorem nextField_pair (hw : ξ.White) (b : LinearData G κ) (hy : Measurable Y)
    (hb : BoundedP Q 2 Y) (l : ℝ) (a a' : ST d) :
    (∫ z, nextField G κ l Y a z * nextField G κ l Y a' z ∂Q.prod ξ.intensity) =
      ξ.variance.toReal * l^2 *
        ∫ z, lift (lag G a) κ Y z * lift (lag G a') κ Y z ∂(base d).prod Q := by
  let _ := ξ.sigmaFinite
  have hi : Integrable (fun z => nextField G κ l Y a z * nextField G κ l Y a' z)
      (Q.prod ξ.intensity) := (nextField_mem hw b hy hb l a).integrable_mul (nextField_mem hw b hy hb l a')
  have hj : Integrable (fun z => lift (lag G a) κ Y z * lift (lag G a') κ Y z)
      ((base d).prod Q) := (lag_plus_sigma b hy hb a).memLp.integrable_mul (lag_plus_sigma b hy hb a').memLp
  rw [integral_prod _ hi,integral_prod_symm _ hj,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let J (z : ST d) := lift (lag G a) κ Y (z,w) * lift (lag G a') κ Y (z,w)
  calc
    _ = ∫ z, (l^2 * J z.1) * z.2^2 ∂(base d).prod ξ.ν := by
      exact integral_congr_ae (ae_of_all _ fun z => by
        simp only [nextField_eq,J,lift,liftIntegrand,stamp]
        ring)
    _ = _ := by
      rw [integral_prod_mul (fun z => l^2 * J z) (fun k => k^2),variance_integral,
        integral_const_mul]
      dsimp only [J]
      ring

theorem ordered_pair_succ (hw : ξ.White) (b : LinearData G κ)
    (η l : ℝ) (n : ℕ) (t : ℝ) (x y : Space d) :
    twoPoint (tensorMeasure ξ.intensity (n+1)) (orderedFn G κ η l (n+1)) t x y =
      ξ.variance.toReal * l^2 *
        ∫ z, lift (lag G (t,x)) κ (orderedFn G κ η l n) z *
          lift (lag G (t,y)) κ (orderedFn G κ η l n) z
            ∂(base d).prod (tensorMeasure ξ.intensity n) := by
  rw [← nextField_pair hw b (orderedFn_meas G b.meas η l n) (orderedFn_bound hw b η l n)]
  exact (splitLast_mp ξ.intensity n).integral_comp' (fun z =>
    nextField G κ l (orderedFn G κ η l n) (t,x) z * nextField G κ l (orderedFn G κ η l n) (t,y) z)

theorem ordered_pair (hw : ξ.White) (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v)
    (η l : ℝ) (n : ℕ) :
    positivePair (tensorMeasure ξ.intensity n) (orderedFn G κ η l n) ∧
      ∀ t x y, expPair (tensorMeasure ξ.intensity n) (orderedFn G κ η l n) t x y =
        ‖η‖ₑ^2 * (ξ.variance * ‖l‖ₑ^2)^n * iteratePair G κ n t (x-y) := by
  induction n with
  | zero =>
    let _ : IsProbabilityMeasure (tensorMeasure ξ.intensity 0) := ⟨Measure.pi_empty_univ _⟩
    constructor
    · intro t x y
      simp only [twoPoint,orderedFn,integral_const,probReal_univ,one_smul]
      exact mul_self_nonneg _
    · intro t x y
      simp only [expPair,twoPoint,orderedFn,integral_const,probReal_univ,one_smul,
        ← sq,ofReal_sq,iteratePair,pow_zero,mul_one]
  | succ n ih =>
    have hv := lag_plus_sigma b (orderedFn_meas G b.meas η l n) (orderedFn_bound hw b η l n)
    constructor
    · intro s u v
      rw [ordered_pair_succ hw b]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (pair_lift (hv (s,u)) (hv (s,v)) hn ih.1).1
    intro s u v
    have he := (pair_lift (hv (s,u)) (hv (s,v)) hn ih.1).2
    rw [expPair,ordered_pair_succ hw b,
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hw.finite,ofReal_sq,he]
    let C := ‖η‖ₑ^2 * (ξ.variance * ‖l‖ₑ^2)^n
    have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top hw.finite (ENNReal.pow_ne_top eNorm_ne_top)))
    have hp : pairIntegral (lag G (s,u)) (lag G (s,v)) κ
        (expPair (tensorMeasure ξ.intensity n) (orderedFn G κ η l n)) =
        C * iteratePair G κ (n+1) s (u-v) := by
      rw [iteratePair,← pairIntegral_lag (A := iteratePair G κ n) b.meas
        (fun _ => (iteratePair_meas G b.meas n).comp measurable_prodMk_left)]
      unfold pairIntegral
      simp_rw [← lintegral_const_mul' _ _ hC]
      exact lintegral_congr fun r => lintegral_congr fun i => lintegral_congr fun j => by
        rw [ih.2];exact mul_assoc _ _ _
    rw [hp,pow_succ]
    dsimp only [C]
    ring

theorem ordered_energy (hw : ξ.White) (b : LinearData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    ‖andersonKernel hw b η l n (t,x)‖ₑ^2 =
      ‖η‖ₑ^2 * (ξ.variance * ‖l‖ₑ^2)^n * Jterm G h n t := by
  have hm := orderedFn_mem hw b η l n (t,x)
  have he := (ordered_pair hw b hn η l n).2 t x x
  rw [pair_diag t x hm,sub_self,← (iterate_representation a br hn b.linear n t).mass] at he
  rw [Lp.eNorm_def,andersonKernel,eLpNorm_congr_ae hm.coeFn_toLp]
  rw [← pnorm_pow zero_lt_two hm.aemeasurable,ENNReal.rpow_two] at he
  simpa only [pnorm,ENNReal.ofReal_ofNat,Jterm] using! he

theorem anderson_factorial (hw : ξ.White) (b : LinearData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    ENNReal.ofReal (factorialWeight n * ‖sym (andersonKernel hw b η l n (t,x))‖^2) =
      ‖η‖ₑ^2 * (ξ.variance * ‖l‖ₑ^2)^n * Jterm G h n t := by
  rw [ordered_factorial (anderson_ordered hw b η l n (t,x)),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm,ordered_energy hw b a br hn]

end BJ2026
