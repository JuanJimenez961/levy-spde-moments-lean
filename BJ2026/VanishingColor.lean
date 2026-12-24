module

public import BJ2026.SpectralDegree
public import BJ2026.HomogeneousExponent
public import BJ2026.DualLift

/-!
# The degenerate spatial color for both Anderson equations
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {w : GaussianWhite d P} {Z : LevyIntegration.Field d Ω} {e : Equation}
  {L : Dynamics} {η l θ : ℝ} [IsSFiniteKernel G]

/-- The exceptional set is negligible in the translation variable even
when the fundamental solution is supported by a sphere. -/
theorem null_color_lift [IsProbabilityMeasure P] (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (h₀ : κ =ᵐ[volume] 0) (hz : Measurable Z) :
    lift S κ Z =ᵐ[(base d).prod P] 0 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (lift_meas S hk hz) measurable_zero)).mpr
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · refine ae_of_all _ fun s => ?_
    have h : ∀ᵐ a ∂(S s).prod volume, κ (a.2 - a.1) = 0 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hk.comp
        (measurable_snd.sub measurable_fst)) measurable_const)).mpr (ae_of_all _ fun y =>
        (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae h₀)
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)] with x hx
    refine ae_of_all _ fun ω => ?_
    change (∫ y, liftIntegrand κ Z ((s,x),ω) y ∂S s) = 0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hx] with y hy
    simp only [liftIntegrand,Prod.swap_prod_mk] at *
    rw [hy,mul_zero]
    rfl
  · simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left
      (measurableSet_eq_fun (lift_meas S hk hz) measurable_zero).compl) measurable_const

theorem GaussianWhite.walsh_null (w : GaussianWhite d P) (hz : Z =ᵐ[(base d).prod P] 0) :
    w.walsh Z = 0 := by
  have hm : MemLp Z 2 ((base d).prod P) := (memLp_congr_ae hz).mpr MemLp.zero
  rw [w.walsh_eq hm,MemLp.toLp_congr hm MemLp.zero hz,MemLp.toLp_zero,map_zero]

theorem GaussianSolution.vanishing (s : GaussianSolution w G κ η θ Z)
    (A : A1 κ h f) (h₀ : f =ᵐ[volume] 0) (u : ST d) :
    pt Z u =ᵐ[P] fun _ => η := by
  let _ := w.probability
  have he : pt (w.convolution G κ Z) u =ᵐ[P] 0 := by
    change ⇑(w.walsh (lift (lag G u) κ Z)) =ᵐ[P] 0
    rw [w.walsh_null (null_color_lift _ A.a.kernel.1
      (A.a.vanish_iff.mpr (A.vanish_iff.mp h₀)) s.pred.measurable)]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [s.eq u,he] with ω hω h
  simp [hω,h]

theorem Mild.vanishing (s : Mild ξ G κ e Z)
    (hk : Measurable κ) (h₀ : κ =ᵐ[volume] 0) (hb : e.b = 0) (u : ST d) :
    pt Z u =ᵐ[P] fun _ => e.η := by
  let _ := ξ.isProbability
  obtain ⟨U,hi,he⟩ := s.equation
  have h := (hi u).congr_ae ξ.isIntegral_zero (s.noise u).predictable (predictable_constant ξ 0)
    (null_color_lift _ hk h₀ (e.noiseLip.continuous.measurable.comp s.pred.measurable))
  filter_upwards [he u,h] with ω hω h'
  simp [hω,h',pt,drift,avg,causal,hb]

theorem scaledLog_constant [IsProbabilityMeasure P]
    (he : ∀ u, pt Z u =ᵐ[P] fun _ => η) (hη : η ≠ 0) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop (𝓝 0) := by
  let v := ‖η‖ₑ ^ (2:ℝ)
  have hv : v ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.mpr hη) eNorm_ne_top).ne'
  have hi : v ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le eNorm_ne_top
  have hm (t : ℝ) : moment P 2 (pt Z (t,x)) = v := by
    calc
      _ = ∫⁻ _ : Ω, v ∂P := lintegral_congr_ae ((he (t,x)).mono fun ω hω => by rw [hω])
      _ = v := by simp
  have ht := EReal.tendsto_coe.mpr ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
    (Real.log v.toReal))
  simp only [zero_mul,EReal.coe_zero,EReal.coe_mul] at ht
  apply ht.congr'
  filter_upwards with t
  rw [scaledLog,hm,ENNReal.log_pos_real hv hi]

theorem GaussianSolution.null_rate (s : GaussianSolution w G κ η θ Z)
    (A : A1 κ h f) (h₀ : f =ᵐ[volume] 0) (hη : η ≠ 0) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop (𝓝 0) := by
  let _ := w.probability
  exact scaledLog_constant (s.vanishing A h₀) hη x

theorem Mild.null_rate (s : Mild ξ G κ e Z) (hk : Measurable κ)
    (h₀ : κ =ᵐ[volume] 0) (hb : e.b = 0) (hη : e.η ≠ 0) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  exact scaledLog_constant (s.vanishing hk h₀ hb) hη x

end BJ2026
