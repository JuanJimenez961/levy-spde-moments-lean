module

public import BJ2026.ClockMoments

/-!
# The obstruction to a joint Brownian time-change law in Example 2
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  {d : ℕ} {ξ : Noise d P} {D : Set (ST d)}

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}

variable [IsProbabilityMeasure P] {r : ℝ}

theorem productChange_covariance [IsProbabilityMeasure Q] (hb : IsBrownianReal W Q)
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hxp : ∀ᵐ x ∂P, 0 ≤ X x) (hyp : ∀ᵐ x ∂P, 0 ≤ Y x)
    (hi : IndepFun X Y P) (θ σ : ℝ) :
    covariance (productChange W θ σ X) (productChange W θ σ Y) (P.prod Q) =
      σ^2 * ∫ x, min (X x) (Y x) ∂P := by
  have he := hi.covariance_eq_zero hx hy
  rw [covariance_eq_sub hx hy,sub_eq_zero] at he
  rw [covariance_eq_sub (productChange_memLp hb hx hxp θ σ)
    (productChange_memLp hb hy hyp θ σ),productChange_product hb hx hy hxp hyp,
    productChange_mean hb hx hxp,productChange_mean hb hy hyp,he]
  ring

omit [IsProbabilityMeasure P] in
theorem clock_positive (hv : 0 < v) (hw : 0 < w)
    (hx : HasLaw X (gammaValue (1/v) (1/v) w) P) :
    MemLp X 2 P ∧ ∀ᵐ x ∂P, 0 < X x := by
  constructor
  · simpa using gammaValue_memLp (by positivity) (by positivity) hw.le (by norm_num : (0:ℝ) < 2) hx
  exact (hx.ae_iff (p := fun s => 0 < s) (by fun_prop)).mpr (gammaValue_positive _ _ hw)

theorem gamma_clock_covariance (hB : IsBrownianReal B P)
    (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hx : HasLaw X (gammaValue (1/v) (1/v) w) P) (hy : HasLaw Y (gammaValue (1/v) (1/v) r) P)
    (hi : IndepFun X Y P) (h₀ : IndepFun (fun ω => (X ω,Y ω)) (fun ω t => B t ω) P) (θ σ : ℝ) :
    covariance (changed B θ σ X) (changed B θ σ Y) P =
      σ^2 * ∫ x, min (X x) (Y x) ∂P := by
  obtain ⟨mx,px⟩ := clock_positive hv hw hx
  obtain ⟨my,py⟩ := clock_positive hv hr hy
  rw [covariance_of_pair_law (changed_meas hB hx.aemeasurable θ σ)
    (changed_meas hB hy.aemeasurable θ σ) (productChange_meas hB hx.aemeasurable _ _)
    (productChange_meas hB hy.aemeasurable _ _)
    (changed_pair_law hB hx.aemeasurable hy.aemeasurable h₀ θ σ)]
  exact productChange_covariance hB mx my (px.mono fun _ h => h.le) (py.mono fun _ h => h.le) hi θ σ

theorem gamma_clock_covariance_pos (hB : IsBrownianReal B P)
    (hs : 0 < σ) (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hx : HasLaw X (gammaValue (1/v) (1/v) w) P) (hy : HasLaw Y (gammaValue (1/v) (1/v) r) P)
    (hi : IndepFun X Y P) (h₀ : IndepFun (fun ω => (X ω,Y ω)) (fun ω t => B t ω) P) (θ : ℝ) :
    0 < covariance (changed B θ σ X) (changed B θ σ Y) P := by
  obtain ⟨mx,px⟩ := clock_positive hv hw hx
  obtain ⟨my,py⟩ := clock_positive hv hr hy
  rw [gamma_clock_covariance hB hv hw hr hx hy hi h₀ θ σ]
  apply mul_pos (by positivity)
  have hp : ∀ᵐ x ∂P, 0 < min (X x) (Y x) :=
    (px.and py).mono (fun x h => lt_min h.1 h.2)
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) (clock_min_integrable mx my)]
  have he : Function.support (fun x => min (X x) (Y x)) =ᵐ[P] univ := by
    filter_upwards [hp] with x h
    exact iff_of_true h.ne' (mem_univ _)
  rw [measure_congr he,measure_univ]
  exact zero_lt_one

theorem gamma_clock_joint_ne {U V : Ω' → ℝ} (hB : IsBrownianReal B P)
    (hs : 0 < σ) (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hx : HasLaw X (gammaValue (1/v) (1/v) w) P) (hy : HasLaw Y (gammaValue (1/v) (1/v) r) P)
    (hi : IndepFun X Y P) (h₀ : IndepFun (fun ω => (X ω,Y ω)) (fun ω t => B t ω) P)
    (hu : MemLp U 2 Q) (hv' : MemLp V 2 Q) (hi' : IndepFun U V Q) (θ : ℝ) :
    P.map (fun ω => (changed B θ σ X ω,changed B θ σ Y ω)) ≠
      Q.map (fun q => (U q,V q)) := by
  intro h
  have e := covariance_of_pair_law (changed_meas hB hx.aemeasurable θ σ)
    (changed_meas hB hy.aemeasurable θ σ) hu.aemeasurable hv'.aemeasurable h
  exact (gamma_clock_covariance_pos hB hs hv hw hr hx hy hi h₀ θ).ne'
    (e.trans (hi'.covariance_eq_zero hu hv'))

end BJ2026
