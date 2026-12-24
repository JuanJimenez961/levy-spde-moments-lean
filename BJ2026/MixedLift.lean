module

public import BJ2026.Equation

/-!
# A Fubini identity for the two-point function of a spatial lift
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

/-- The uncentered second moment at two spatial points. -/
def twoPoint (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (s : ℝ) (u v : Space d) : ℝ :=
  ∫ ω, Z ((s,u),ω) * Z ((s,v),ω) ∂P

def positivePair (P : Measure Ω) (Z : LevyIntegration.Field d Ω) :=
  ∀ s u v, 0 ≤ twoPoint P Z s u v

theorem twoPoint_meas [SFinite P] (hz : Measurable Z) (s : ℝ) :
    Measurable (Function.uncurry (twoPoint P Z s)) :=
  ((hz.comp ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_snd)).mul
    (hz.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

omit [IsSFiniteKernel R] in
theorem plus_mul (hs : Plus P S κ Z) (hr : Plus P R κ Z) :
    (∫⁻ z, liftMass S κ Z z * liftMass R κ Z z ∂(base d).prod P) ≠ ∞ := by
  have h := (liftMass_meas S hs.kernel hs.meas).pow_const (2:ℝ)
  have ht := ENNReal.add_ne_top.mpr ⟨hs.finite, hr.finite⟩
  rw [← lintegral_add_left h] at ht
  refine ne_top_of_le_ne_top ht (lintegral_mono fun z => ?_)
  simp only [ENNReal.rpow_two,sq]
  rcases le_total (liftMass S κ Z z) (liftMass R κ Z z) with ha | ha
  · exact (mul_le_mul_left ha _).trans le_add_self
  · exact (mul_le_mul_right ha _).trans le_self_add

def crossMass (S R : Kernel ℝ (Space d)) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (P : Measure Ω) (a : ST d) :=
  ∫⁻ ω, liftMass S κ Z (a,ω) * liftMass R κ Z (a,ω) ∂P

theorem crossMass_finite [SFinite P] (hs : Plus P S κ Z) (hr : Plus P R κ Z) :
    ∀ᵐ a ∂base d, crossMass S R κ Z P a ≠ ∞ := by
  have hm : Measurable (fun z => liftMass S κ Z z * liftMass R κ Z z) := (liftMass_meas S hs.kernel hs.meas).mul (liftMass_meas R hs.kernel hs.meas)
  have h := plus_mul hs hr
  rw [lintegral_prod _ hm.aemeasurable] at h
  exact ae_lt_top hm.lintegral_prod_right' h |>.mono fun _ ha => ha.ne

def weightedPair (S R : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) (P : Measure Ω) (a : ST d) :=
  ∫⁻ u, ∫⁻ v, ENNReal.ofReal (twoPoint P Z a.1 u v) * (‖κ (a.2-u)‖ₑ * ‖κ (a.2-v)‖ₑ)
    ∂R a.1 ∂S a.1

theorem mixed_lift [SFinite P] (hk : Measurable κ) (hn : ∀ v, 0 ≤ κ v)
    (hz : Measurable Z) (hp : positivePair P Z) (h : crossMass S R κ Z P a ≠ ∞) :
    0 ≤ (∫ ω, lift S κ Z (a,ω) * lift R κ Z (a,ω) ∂P) ∧
    ENNReal.ofReal (∫ ω, lift S κ Z (a,ω) * lift R κ Z (a,ω) ∂P) =
      weightedPair S R κ Z P a := by
  let M := (S a.1).prod (R a.1)
  let F (p : Space d × Space d) (ω : Ω) :=
    liftIntegrand κ Z (a,ω) p.1 * liftIntegrand κ Z (a,ω) p.2
  have hm : Measurable (Function.uncurry F) :=
    ((liftIntegrand_meas hk hz).comp ((measurable_const.prodMk measurable_snd).prodMk
      measurable_fst.fst)).mul ((liftIntegrand_meas hk hz).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst.snd))
  have hi : Integrable (Function.uncurry F) (M.prod P) := by
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
    rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
    refine lt_of_eq_of_lt (b := crossMass S R κ Z P a) ?_ (lt_top_iff_ne_top.mpr h)
    apply lintegral_congr
    intro ω
    have h' : Measurable (fun v => ‖liftIntegrand κ Z (a,ω) v‖ₑ) :=
      ((liftIntegrand_meas hk hz).comp measurable_prodMk_left).eNorm
    simp only [Function.uncurry,F,eNorm_mul]
    exact lintegral_prod_mul h'.aemeasurable h'.aemeasurable
  have hω (ω : Ω) : lift S κ Z (a,ω) * lift R κ Z (a,ω) = ∫ p, F p ω ∂M :=
    (integral_prod_mul (liftIntegrand κ Z (a,ω)) (liftIntegrand κ Z (a,ω))).symm
  have hF (p : Space d × Space d) :
      (∫ ω, F p ω ∂P) = twoPoint P Z a.1 p.1 p.2 * (κ (a.2-p.1) * κ (a.2-p.2)) := by
    rw [twoPoint,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)
  have h0 (p) : 0 ≤ ∫ ω, F p ω ∂P := by
    rw [hF]
    exact mul_nonneg (hp _ _ _) (mul_nonneg (hn _) (hn _))
  simp_rw [hω]
  rw [← integral_integral_swap hi]
  refine ⟨integral_nonneg h0,?_⟩
  have hi' : Integrable (fun p => ∫ ω, F p ω ∂P) M := hi.integral_prod_left
  have hm' : Measurable (fun p => ENNReal.ofReal (∫ ω, F p ω ∂P)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ h0)]
  unfold M
  rw [lintegral_prod _ hm'.aemeasurable]
  refine lintegral_congr fun u => lintegral_congr fun v => ?_
  rw [hF,ENNReal.ofReal_mul (hp _ _ _),ENNReal.ofReal_mul (hn _)]
  simp only [Real.eNorm_of_nonneg (hn _)]

theorem weightedPair_auto [SFinite P] (hk : Measurable κ) (hz : Measurable Z) (s : ℝ) :
    (∫⁻ w, weightedPair S R κ Z P (s,w)) =
      ∫⁻ u, ∫⁻ v, ENNReal.ofReal (twoPoint P Z s u v) * auto κ (u-v) ∂R s ∂S s := by
  let F (w : Space d) (p : Space d × Space d) :=
    ENNReal.ofReal (twoPoint P Z s p.1 p.2) * (‖κ (w-p.1)‖ₑ * ‖κ (w-p.2)‖ₑ)
  have hm : Measurable (Function.uncurry F) :=
    (((twoPoint_meas (P := P) hz s).comp measurable_snd).ennreal_ofReal).mul
      ((hk.comp (measurable_fst.sub measurable_snd.fst)).eNorm.mul
        (hk.comp (measurable_fst.sub measurable_snd.snd)).eNorm)
  have hl (w : Space d) : weightedPair S R κ Z P (s,w) =
      ∫⁻ p, F w p ∂(S s).prod (R s) :=
    (lintegral_prod _ ((hm.comp (measurable_prodMk_left (x := w))).aemeasurable)).symm
  have hm' : Measurable (fun p => ∫⁻ w, F w p) := hm.lintegral_prod_left'
  simp_rw [hl]
  rw [lintegral_lintegral_swap hm.aemeasurable,lintegral_prod _ hm'.aemeasurable]
  refine lintegral_congr fun u => lintegral_congr fun v => ?_
  have ha : Measurable (fun w => ‖κ (w-u)‖ₑ * ‖κ (w-v)‖ₑ) :=
    (hk.comp (measurable_id.sub measurable_const)).eNorm.mul
      (hk.comp (measurable_id.sub measurable_const)).eNorm
  dsimp only [F]
  rw [← auto_sub,lintegral_const_mul _ ha]

def pairIntegral (S R : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (A : ℝ → Space d → Space d → ℝ≥0∞) :=
  ∫⁻ s, ∫⁻ u, ∫⁻ v, A s u v * auto κ (u-v) ∂R s ∂S s ∂dt

def expPair (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (s : ℝ) (u v : Space d) :=
  ENNReal.ofReal (twoPoint P Z s u v)

theorem pair_lift [SFinite P] (hs : Plus P S κ Z) (hr : Plus P R κ Z)
    (hn : ∀ v, 0 ≤ κ v) (hp : positivePair P Z) :
    0 ≤ (∫ z, lift S κ Z z * lift R κ Z z ∂(base d).prod P) ∧
    ENNReal.ofReal (∫ z, lift S κ Z z * lift R κ Z z ∂(base d).prod P) =
      pairIntegral S R κ (expPair P Z) := by
  let F : ST d × Ω → ℝ := fun z => lift S κ Z z * lift R κ Z z
  have hi : Integrable F ((base d).prod P) := hs.memLp.integrable_mul hr.memLp
  have hm : Measurable F := (lift_meas S hs.kernel hs.meas).mul (lift_meas R hs.kernel hs.meas)
  have hn' : ∀ᵐ a ∂base d, 0 ≤ ∫ ω, F (a,ω) ∂P :=
    (crossMass_finite hs hr).mono fun _ ha => (mixed_lift hs.kernel hn hs.meas hp ha).1
  rw [integral_prod _ hi]
  refine ⟨integral_nonneg_of_ae hn',?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi.integral_prod_left hn']
  have he : ∀ᵐ a ∂base d, ENNReal.ofReal (∫ ω, F (a,ω) ∂P) = weightedPair S R κ Z P a :=
    (crossMass_finite hs hr).mono fun _ ha => (mixed_lift hs.kernel hn hs.meas hp ha).2
  rw [lintegral_congr_ae he]
  have hm' : AEMeasurable (weightedPair S R κ Z P) (base d) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal.aemeasurable.congr he
  rw [base,lintegral_prod _ hm']
  exact lintegral_congr fun s => weightedPair_auto hs.kernel hs.meas s

end BJ2026
