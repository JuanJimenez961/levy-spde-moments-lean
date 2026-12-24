module

public import BJ2026.TensorSpectrum

/-!
# Example 7. Extended covariance on the coordinate hyperplanes
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {k f : Fin d → Space 1 → ℝ} {h g : Fin d → Space 1 → ℂ}
  {K F G H : Space d → ℂ} {u : ℕ → 𝓢(Space 1,ℂ)}

theorem lintegral_coordinates (p : Fin d → ℝ → ℝ≥0∞) (hp : ∀ i, Measurable (p i)) :
    (∫⁻ x : Fin d → ℝ, ∏ i, p i (x i) ∂Measure.pi (fun _ => volume)) =
      ∏ i, ∫⁻ x, p i x := by
  induction d with
  | zero => simp
  | succ n ih =>
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) =>
      (volume : Measure ℝ)) 0).symm _
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.prod_univ_succ,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
    rw [← ih (fun i => p i.succ) (fun i => hp _)]
    exact lintegral_prod_mul (hp 0).aemeasurable (Measurable.aemeasurable
      (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ => (hp i.succ).comp (measurable_pi_apply i)))

theorem tensorFn_lintegral (p : Fin d → Space 1 → ℝ≥0∞) (hp : ∀ i, Measurable (p i)) :
    (∫⁻ x, tensorFn p x) = ∏ i, ∫⁻ x, p i x := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm _
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (tensorFn p)]
  change (∫⁻ x : Fin d → ℝ, ∏ i, (p i ∘ linePoint) (x i)
    ∂Measure.pi (fun _ => volume)) = _
  rw [lintegral_coordinates _ (fun i => (hp i).comp linePoint.continuous.measurable)]
  exact Finset.prod_congr rfl fun i _ => linePoint.measurePreserving.lintegral_comp'
    (hp i).aemeasurable

theorem eNorm_real_prod (v : Fin d → ℝ) (s : Finset (Fin d)) :
    ‖∏ i ∈ s, v i‖ₑ = ∏ i ∈ s, ‖v i‖ₑ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi h => rw [Finset.prod_insert hi,Finset.prod_insert hi,eNorm_mul,h]

/-- The representative at a point is the actual integral, also on coordinate hyperplanes. -/
theorem tensor_auto (hk : ∀ i, Measurable (k i)) (x : Space d) :
    auto (tensorFn k) x = ∏ i, auto (k i) (axisPoint i x) := by
  let p (i : Fin d) (w : Space 1) := ‖k i w‖ₑ * ‖k i (w + axisPoint i x)‖ₑ
  have hp (i) : Measurable (p i) :=
    (hk i).eNorm.mul ((hk i).comp (measurable_id.add measurable_const)).eNorm
  refine Eq.trans ?_ (tensorFn_lintegral p hp)
  apply lintegral_congr
  intro w
  simp only [tensorFn,eNorm_real_prod,p,Finset.prod_mul_distrib,axisPoint_add]

theorem axisPoint_quasi (i : Fin d) :
    QuasiMeasurePreserving (axisPoint i) volume volume :=
  linePoint.measurePreserving.quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).quasiMeasurePreserving)

theorem tensor_continuity (hb : ∀ i, A2 (k i) (h i) (f i)) :
    ∀ᵐ x ∂volume, ContinuousAt (tensorFn k) x ∧ ContinuousAt (tensorFn f) x := by
  have ht : ∀ᵐ x ∂volume, ∀ i : Fin d, axisPoint i x ≠ 0 :=
    ae_all_iff.mpr fun i => (axisPoint_quasi i).ae
      (show ∀ᵐ y : Space 1 ∂volume, y ≠ 0 from ae_iff.mpr (by simp))
  filter_upwards [ht] with x hx
  constructor
  · exact tendsto_finsetProd (Finset.univ : Finset (Fin d)) fun i _ =>
      ((hb i).kernel_cont _ (hx i)).comp (axisPoint_cont i).continuousAt
  · exact tendsto_finsetProd (Finset.univ : Finset (Fin d)) fun i _ =>
      ((hb i).cov_cont _ (hx i)).comp (axisPoint_cont i).continuousAt

end BJ2026
