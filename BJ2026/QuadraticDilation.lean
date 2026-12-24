module

public import BJ2026.UnitRayleigh

/-!
# Dilation from the weighted frequency space to Lebesgue measure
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

variable {J : Space d → Space d → ℝ≥0∞}

structure FormDilation (W J : Space d → Space d → ℝ≥0∞) (r : ℝ)
    (U : Space d → ℝ≥0∞) : Prop where
  source : Measurable (Function.uncurry W)
  target : Measurable (Function.uncurry J)
  scale : 0 < r
  meas : Measurable U
  finite : ∀ x, U x ≠ ∞
  pos : ∀ x, 0 < U x
  square : ∀ x, timePower d r * (U x * U x) = greenWeight 1 x
  kernel : ∀ x y, J (r • x) (r • y) = U x * U y * W x y

theorem FormDilation.mass (B : FormDilation W J r U) (hf : Measurable F)
    (hv : Measurable V) (he : ∀ x, V (r • x) = U x * F x) :
    pairing volume V V = pairing (greenMeasure d) F F := by
  have hm : Measurable (fun x => V x * V x) := hv.mul hv
  rw [pairing,pairing,green_integral (show Measurable (fun x => F x * F x) from hf.mul hf),
    spatial_dilate hm B.scale,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
      (Nat.cast_nonneg d) ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun x => ?_
  rw [he,← B.square x]
  unfold timePower
  ring

theorem FormDilation.form (B : FormDilation W J r U) (hf : Measurable F)
    (hv : Measurable V) (he : ∀ x, V (r • x) = U x * F x) :
    pairing volume V (walk volume J V) =
    pairing (greenMeasure d) F (walk (greenMeasure d) W F) := by
  have hm : Measurable (fun z : Space d × Space d => V z.1 * V z.2 * J z.1 z.2) :=
    ((hv.comp measurable_fst).mul (hv.comp measurable_snd)).mul B.target
  have hm' : Measurable (fun z : Space d × Space d => F z.1 * F z.2 * W z.1 z.2) :=
    ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).mul B.source
  have hi : ENNReal.ofReal r ^ (d:ℝ) ≠ ∞ := timePower_finite _ B.scale
  rw [pairing_walk_integral B.source hf,pairing_walk_integral B.target hv,
    green_integral hm'.lintegral_prod_right',spatial_dilate hm.lintegral_prod_right' B.scale,
    ← lintegral_const_mul' _ _ hi]
  refine lintegral_congr fun x => ?_
  have h₁ : Measurable (fun y => V (r • x) * V y * J (r • x) y) := by
    simpa only [Function.comp_def] using hm.comp (measurable_prodMk_left (x := r • x))
  have h₂ : Measurable (fun y => F x * F y * W x y) := by
    simpa only [Function.comp_def] using hm'.comp (measurable_prodMk_left (x := x))
  simp only
  rw [green_integral h₂,spatial_dilate h₁ B.scale,← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hi hi),
    ← lintegral_const_mul' _ _ (greenWeight_finite _)]
  refine lintegral_congr fun y => ?_
  rw [he,he,B.kernel,← B.square x,← B.square y]
  unfold timePower
  ring

theorem FormDilation.unit (B : FormDilation W J r U) :
    unitRayleigh volume J = unitRayleigh (greenMeasure d) W := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun V => iSup_le fun hv => iSup_le fun hi => iSup_le fun h₁ => ?_
    let F (x : Space d) := V (r • x) / U x
    have hf : Measurable F := (hv.comp (measurable_const_smul r)).div B.meas
    have he (x : Space d) : V (r • x) = U x * F x :=
      (ENNReal.mul_div_cancel (B.pos x).ne' (B.finite x)).symm
    rw [B.form hf hv he]
    exact unitRayleigh_test W hf (fun x => ENNReal.div_ne_top (hi _) (B.pos x).ne')
      ((B.mass hf hv he).symm.trans h₁)
  refine iSup_le fun F => iSup_le fun hf => iSup_le fun hi => iSup_le fun h₁ => ?_
  let V (x : Space d) := U (r⁻¹ • x) * F (r⁻¹ • x)
  have hv : Measurable V := (B.meas.mul hf).comp (measurable_const_smul r⁻¹)
  have he (x : Space d) : V (r • x) = U x * F x := by
    simp only [V,inv_smul_smul₀ B.scale.ne']
  rw [← B.form hf hv he]
  exact unitRayleigh_test J hv (fun x => ENNReal.mul_ne_top (B.finite _) (hi _))
    ((B.mass hf hv he).trans h₁)

end BJ2026
