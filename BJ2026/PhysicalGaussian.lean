module

public import BJ2026.PhysicalStationarity
public import BJ2026.GaussianRate

/-!
# The Gaussian comparison equation on the closed positive half-line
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


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

variable {h : Space d → ℂ} {c : Space d → ℝ} {W : ColoredFamily d Ω}

open scoped RealInnerProductSpace
variable {R : NoiseSet d → ℝ≥0 → Ω → ℝ} {n : ℕ} {x y : Space d} {l θ : ℝ}
  {g : ℝ → Space d → ℝ} {J : Dynamics}

variable {w : GaussianWhite d P} {a₀ : ℝ}

/-- On the physical interval, no integrability condition is imposed on
negative-time values of the field. -/
structure GaussianOn (w : GaussianWhite d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (η θ : ℝ) (Z : LevyIntegration.Field d Ω) : Prop where
  pred : w.clock.Predictable Z
  bound : UniformMoment P 2 Z
  domain : ∀ a : ST d, 0 ≤ a.1 → MemLp (lift (lag G a) κ Z) 2 ((base d).prod P)
  eq : ∀ a : ST d, 0 ≤ a.1 → pt Z a =ᵐ[P] (fun ω => η + pt (w.convolution G κ Z) a ω * θ)

theorem UniformMoment.freeExtension_bound [IsProbabilityMeasure P]
    (h : UniformMoment P p Z) (hp : 0 < p) (hz : Measurable Z) (η : ℝ) :
    BoundedP P p (freeExtension η Z) := by
  intro T hT
  let C := ⨆ a : ST d, ⨆ _ : a.1 ∈ Icc 0 T, moment P p (pt Z a)
  have hf : C^p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (h T hT)
  refine ⟨C^p⁻¹ + ‖η‖ₑ,ENNReal.add_ne_top.mpr ⟨hf,eNorm_ne_top⟩,fun a ha => ?_⟩
  by_cases ht : 0 ≤ a.1
  · refine le_trans ?_ le_self_add
    rw [freeExtension_pt _ _ ht,pnorm_le hp (pt_meas hz a).aemeasurable,ENNReal.rpow_inv_rpow hp.ne']
    exact le_iSup_of_le a (le_iSup_of_le (show a.1 ∈ Icc 0 T from ⟨ht,ha⟩) le_rfl)
  · have he : pt (freeExtension η Z) a = fun _ => η := by
      funext ω
      simp [pt,freeExtension,ht]
    rw [he,pnorm_const hp]
    exact le_add_self

theorem GaussianOn.extension (s : GaussianOn w G κ η θ Z) :
    GaussianSolution w G κ η θ (freeExtension η Z) := by
  let _ := w.probability
  refine ⟨freeExtension_pred s.pred η,s.bound.freeExtension_bound zero_lt_two s.pred.measurable η,
    fun a => ?_⟩
  have he : lift (lag G a) κ (freeExtension η Z) = lift (lag G a) κ Z :=
    freeExtension_lift G κ η Z id a
  change pt (freeExtension η Z) a =ᵐ[P]
    (fun ω => η + w.walsh (lift (lag G a) κ (freeExtension η Z)) ω * θ)
  rw [he]
  by_cases ha : 0 ≤ a.1
  · rw [freeExtension_pt _ _ ha]
    exact s.eq a ha
  · rw [lift_zero_time _ _ _ (le_of_not_ge ha),w.walsh_zero]
    exact ae_of_all _ (fun ω => by simp [pt,freeExtension,ha])

theorem GaussianOn.initial (s : GaussianOn w G κ η θ Z) (x : Space d) :
    pt Z (0,x) =ᵐ[P] fun _ => η := by
  have he := s.eq (0,x) le_rfl
  change pt Z (0,x) =ᵐ[P] (fun ω => η + w.walsh (lift (lag G (0,x)) κ Z) ω * θ) at he
  rw [lift_zero_time _ _ _ (a := (0,x)) le_rfl,w.walsh_zero] at he
  filter_upwards [he,Lp.coeFn_zero ℝ 2 P] with ω hω hz
  simpa only [hz,Pi.zero_apply,zero_mul,add_zero] using hω

variable [IsSFiniteKernel G]

theorem GaussianSolution.onNonneg (s : GaussianSolution w G κ η θ Z) (b : LinearData G κ) :
    GaussianOn w G κ η θ Z :=
  ⟨s.pred,s.bound.uniform zero_lt_two s.pred.measurable,
    fun a _ => (lag_plus b s.pred s.bound a).memLp,fun a _ => s.eq a⟩

theorem gaussianOn_exists_unique (w : GaussianWhite d P) (b : KernelData G κ) (η θ : ℝ) :
    ∃ Z, GaussianOn w G κ η θ Z ∧
      (∀ x, pt Z (0,x) =ᵐ[P] fun _ => η) ∧
      (∃ F : ST d → Lp ℝ 2 P, ContinuousOn F {a | 0 ≤ a.1} ∧
        ∀ a, 0 ≤ a.1 → (F a : Ω → ℝ) =ᵐ[P] pt Z a) ∧
      ∀ Y, GaussianOn w G κ η θ Y → ∀ a, 0 ≤ a.1 → pt Y a =ᵐ[P] pt Z a := by
  obtain ⟨Z,hz,hc,he⟩ := gaussian_exists_unique w b η θ
  have hr : Regular w.clock Z := ⟨hz.pred,hz.bound,hc⟩
  obtain ⟨F,hF,hf⟩ := hr.L2
  have hs := hz.onNonneg b.toLinearData
  refine ⟨Z,hs,hs.initial,⟨F,hF.continuousOn,fun a _ => hf a⟩,fun Y h a ha => ?_⟩
  rw [← freeExtension_pt Y η ha]
  exact he _ h.extension a

theorem GaussianOn.comparison {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {ξ : Noise d Q} {V : LevyIntegration.Field d Ω'}
    (g : GaussianOn w G κ e.η θ Z) (hw : ξ.White)
    (s : MildOn ξ G κ e V) (hu : UniformMoment Q 2 V) (b : HypothesisB G h)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r)
    (he : θ^2 = ξ.variance.toReal * l^2) (ht : 0 ≤ t) (x : Space d) :
    moment Q 2 (pt V (t,x)) = moment P 2 (pt Z (t,x)) := by
  rw [← freeExtension_pt V e.η (a := (t,x)) ht,← freeExtension_pt Z e.η (a := (t,x)) ht]
  exact second_moment_comparison hw s.extension ((freeExtension_uniform _ _ _ _).mpr hu)
    g.extension (b.data a₁.a a₂.nonneg a₂.even) a₁.a b.rapid a₂.nonneg hb hl he t x

/-- The comparison holds already for the real two-point moments of
corresponding Picard iterates, even on different probability spaces. -/
theorem Picard.gaussian_pair {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {w : GaussianWhite d Q} {U : ℕ → LevyIntegration.Field d Ω'}
    (hx : Picard ξ G κ e X) (hg : WalshPicard w G κ e.η θ U)
    (hw : ξ.White) (b : LinearData G κ) (hn : ∀ x, 0 ≤ κ x)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (he : θ^2 = ξ.variance.toReal * l^2)
    (n : ℕ) (t : ℝ) (x y : Space d) :
    twoPoint P (X n) t x y = twoPoint Q (U n) t x y := by
  have hθ : ‖θ‖ₑ^2 = ξ.variance * ‖l‖ₑ^2 := by
    rw [← ofReal_sq,he,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hw.finite,ofReal_sq]
  obtain ⟨hp,h₁⟩ := hx.linear_pair hw b hn hb hl n
  obtain ⟨hq,h₂⟩ := hg.pair b hn n
  have H : expPair P (X n) t x y = expPair Q (U n) t x y := by rw [h₁,h₂,hθ]
  simpa only [expPair,ENNReal.toReal_ofReal (hp t x y),ENNReal.toReal_ofReal (hq t x y)] using
    congrArg ENNReal.toReal H

/-- Given the driving Gaussian white noise, construct the comparison
solution with the coefficient √m₂ times λ. -/
theorem MildOn.gaussian_comparison {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : HypothesisB G h) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (w : GaussianWhite d Q) :
    ∃ Y, GaussianOn w G κ e.η (Real.sqrt ξ.variance.toReal * l) Y ∧
      ∀ t, 0 ≤ t → ∀ x, moment P 2 (pt Z (t,x)) = moment Q 2 (pt Y (t,x)) := by
  obtain ⟨Y,hY,_⟩ := gaussianOn_exists_unique w (b.data a₁.a a₂.nonneg a₂.even)
    e.η (Real.sqrt ξ.variance.toReal * l)
  exact ⟨Y,hY,fun _ ht => hY.comparison hw s hu b a₁ a₂ hb hl
    (by rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]) ht⟩

end BJ2026
