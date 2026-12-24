module

public import BJ2026.MixedLift

/-!
# The uncentered covariance of a drift-free Picard step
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


variable {S R : Kernel ℝ (Space d)} [IsSFiniteKernel S] [IsSFiniteKernel R]
    {x y : Space d}

theorem centered_product [IsProbabilityMeasure P] {I J : Ω → ℝ}
    (hi : MemLp I 2 P) (hj : MemLp J 2 P) (hI : ∫ ω, I ω ∂P = 0)
    (hJ : ∫ ω, J ω ∂P = 0) (c : ℝ) :
    (∫ ω, (c+I ω) * (c+J ω) ∂P) = c^2 + ∫ ω, I ω * J ω ∂P := by
  have h₁ := (hi.integrable (by norm_num)).mul_const c
  have h₂ := (hj.integrable (by norm_num)).const_mul c
  have h₃ : Integrable (fun ω => I ω * J ω) P := hi.integrable_mul hj
  simp_rw [show ∀ ω, (c+I ω)*(c+J ω) = c^2 + I ω*c + c*J ω + I ω*J ω by intro ω; ring]
  have ha : Integrable (fun ω => c^2 + I ω*c) P := (integrable_const _).add h₁
  have hb : Integrable (fun ω => c^2 + I ω*c + c*J ω) P := ha.add h₂
  rw [integral_add hb h₃,integral_add ha h₂,integral_add (integrable_const _) h₁,
    integral_mul_const,integral_const_mul,hI,hJ]
  simp

theorem Step.noDrift (s : Step ξ G κ e Z Y) (hb : e.b = 0) :
    ∃ U, Stochastic ξ G κ (e.σ ∘ Z) U ∧ ∀ a, pt Y a =ᵐ[P] (fun _ => e.η) + pt U a := by
  obtain ⟨U,hU,hY⟩ := s
  refine ⟨U,hU,fun a => ?_⟩
  have hd : pt (drift G (e.b ∘ Z)) a = 0 := by
    funext ω
    simp [drift,pt,avg,causal,hb]
  simpa only [hd,add_zero] using hY a

variable [IsSFiniteKernel G]

theorem Step.twoPoint (s : Step ξ G κ e Z Y) (hw : ξ.White)
    (b : LinearData G κ) (hz : Regular ξ Z) (hb : e.b = 0) (t : ℝ) (x y : Space d) :
    BJ2026.twoPoint P Y t x y = e.η^2 + ξ.variance.toReal *
      ∫ z, lift (lag G (t,x)) κ (e.σ ∘ Z) z * lift (lag G (t,y)) κ (e.σ ∘ Z) z
          ∂(base d).prod P := by
  let _ := ξ.isProbability
  obtain ⟨U,hU,hY⟩ := s.noDrift hb
  have h := hz.comp e.noiseLip
  have hd := lag_domain b h.pred h.bound
  have hm (a : ST d) := hw.memLp (hd a).predictable (hd a).energy (hU a)
  have hc (a : ST d) := hw.mean_zero (hd a).predictable (hd a).energy (hU a)
  rw [← hw.covariance (hd (t,x)).predictable (hd (t,y)).predictable (hd _).energy
    (hd _).energy (hU _) (hU _),← centered_product (hm _) (hm _) (hc _) (hc _)]
  apply integral_congr_ae
  filter_upwards [hY (t,x),hY (t,y)] with ω hx hy
  exact congrArg₂ (· * ·) hx hy

theorem Step.pair (s : Step ξ G κ e Z Y) (hw : ξ.White) (b : LinearData G κ)
    (hn : ∀ v, 0 ≤ κ v) (hz : Regular ξ Z) (hb : e.b = 0) (hp : positivePair P (e.σ ∘ Z))
    (t : ℝ) (x y : Space d) :
    0 ≤ BJ2026.twoPoint P Y t x y ∧
    expPair P Y t x y = ‖e.η‖ₑ^2 + ξ.variance *
      pairIntegral (lag G (t,x)) (lag G (t,y)) κ (expPair P (e.σ ∘ Z)) := by
  let _ := ξ.isProbability
  have h := hz.comp e.noiseLip
  have hv := lag_plus b h.pred h.bound
  obtain ⟨h₁,h₂⟩ := pair_lift (hv (t,x)) (hv (t,y)) hn hp
  unfold expPair
  rw [s.twoPoint hw b hz hb]
  refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg h₁),?_⟩
  rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg h₁),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hw.finite,h₂]
  congr 1
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

omit [IsSFiniteKernel G] in
theorem pair_diag (t : ℝ) (x : Space d) (hh : MemLp (pt Z (t,x)) 2 P) :
    expPair P Z t x x = moment P 2 (pt Z (t,x)) := by
  unfold expPair twoPoint
  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable
    (fun ω => Z ((t,x),ω)*Z ((t,x),ω)) P from hh.integrable_mul hh)
    (ae_of_all _ fun _ => mul_self_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [pt,← sq,ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

end BJ2026
