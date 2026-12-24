module

public import BJ2026.CovarianceSets

/-!
# Countable additivity of the martingale measure in L²
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {X : ColoredFamily d Ω}
  {D E : NoiseSet d}
open scoped RealInnerProductSpace
variable {ι : Type*} [Countable ι] {B : ι → NoiseSet d}

/-- A positive dominating covariance suffices. Orthogonality is unnecessary. -/
theorem hasSum_nonneg_inner {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : J → V} {v : V} (hn : ∀ i j, 0 ≤ ⟪u i,u j⟫)
    (hi : ∀ j, HasSum (fun i => ⟪u i,u j⟫) ⟪v,u j⟫)
    (hv : HasSum (fun i => ⟪u i,v⟫) ⟪v,v⟫) : HasSum u v := by
  have hle (s : Finset J) : ‖(∑ i ∈ s, u i) - v‖^2 ≤ ‖v‖^2 - ∑ i ∈ s, ⟪u i,v⟫ := by
    have h : ‖∑ i ∈ s, u i‖ ^ 2 ≤ ∑ i ∈ s, ⟪u i,v⟫ := by
      rw [← real_inner_self_eq_norm_sq,inner_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sum_inner,real_inner_comm v (u i)]
      exact sum_le_hasSum s (fun j _ => hn j i) (hi i)
    rw [norm_sub_sq_real,sum_inner]
    linarith
  have hl : Tendsto (fun s : Finset J => ‖(∑ i ∈ s, u i) - v‖^2) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := ‖v‖ ^ 2)).sub hv
    rw [real_inner_self_eq_norm_sq,sub_self] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => sq_nonneg _)
      hle
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using! hl.sqrt

theorem NoiseSet.covariance_integrable (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    IntegrableOn (fun y => ∫ z in E.region, f (y-z)) D.region := by
  have hf := NoiseSet.cross_finite A.a.kernel.1 (spectral_local A.a A.b hn) D E
  have hi := (signed_pair A.a.kernel.1 hn measurable_const measurable_const hf).2.1
  simp only [one_mul] at hi
  refine hi.integral_prod_left.congr (ae_of_all _ fun y => integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae
    ((volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae (A.autocorrelation hn))]
    with z hz
  exact (congrArg ENNReal.toReal hz).trans (ENNReal.toReal_ofReal (A.pos _))

namespace IsColored
variable (H : IsColored ξ κ X) (hw : ξ.White) (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)

def vector (D : NoiseSet d) (t : ℝ≥0) :=
  ((H.martingale hw A hn D).2 t).toLp _

theorem vector_pair (D E : NoiseSet d) (t : ℝ≥0) :
    ⟪H.vector hw A hn D t,H.vector hw A hn E t⟫ =
      ξ.variance.toReal * (t:ℝ) * ∫ y in D.region, ∫ z in E.region, f (y-z) := by
  rw [vector,vector,inner_toLp,H.covariance hw A hn,min_self]

theorem countably_additive (hd : Pairwise (fun i j => Disjoint (B i).region (B j).region))
    (he : (⋃ i, (B i).region) = D.region) (t : ℝ≥0) :
    HasSum (fun i => H.vector hw A hn (B i) t) (H.vector hw A hn D t) := by
  have hsum (E : NoiseSet d) :
      HasSum (fun i => ⟪H.vector hw A hn (B i) t,H.vector hw A hn E t⟫)
        ⟪H.vector hw A hn D t,H.vector hw A hn E t⟫ := by
    simp_rw [H.vector_pair hw A hn]
    have hi := NoiseSet.covariance_integrable A hn D E
    rw [← he] at hi ⊢
    exact (hasSum_integral_iUnion (fun i => (B i).meas) hd hi).mul_left _
  refine hasSum_nonneg_inner (fun i j => ?_) (fun j => hsum (B j)) (hsum D)
  rw [H.vector_pair hw A hn]
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg t.coe_nonneg)
    (integral_nonneg (fun _ => integral_nonneg (fun _ => A.pos _)))

end IsColored

end BJ2026
