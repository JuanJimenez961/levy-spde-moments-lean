module

public import BJ2026.TestMartingale
public import BJ2026.ShiftNoise
public import BJ2026.PhysicalCells

/-!
# Covariance and predictable covariation on bounded Borel sets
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

theorem NoiseSet.cross_finite (hk : Measurable κ) (hs : SpatialFinite κ) (D E : NoiseSet d) :
    spatialPlus κ (volume.restrict D.region) (volume.restrict E.region)
      (fun _ => 1) (fun _ => 1) ≠ ∞ := by
  have hn (D : NoiseSet d) : (∫⁻ w, positiveConv κ (volume.restrict D.region)
      (fun _ => ‖(1:ℝ)‖ₑ) w ^ (2:ℝ)) ≠ ∞ := by
    simpa only [positiveConv,eNorm_one,one_mul] using hs _ D.meas D.bound
  have hm (D : NoiseSet d) := (positiveConv_meas (volume.restrict D.region) hk
    (measurable_const (a := ‖(1:ℝ)‖ₑ))).aemeasurable (μ := volume)
  rw [spatialPlus,← auto_pair hk (measurable_const (a := ‖(1:ℝ)‖ₑ))
    (measurable_const (a := ‖(1:ℝ)‖ₑ))]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hn D))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hn E)))
    (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two (hm D) (hm E))

theorem NoiseSet.cross (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    (∫ w, D.test κ w * E.test κ w) = ∫ y in D.region, ∫ z in E.region, f (y-z) := by
  have hf := NoiseSet.cross_finite A.a.kernel.1 (spectral_local A.a A.b hn) D E
  have he := (signed_pair A.a.kernel.1 hn measurable_const measurable_const hf).2.2
  simp only [spConv,one_mul,NoiseSet.test] at he ⊢
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae
    ((volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae (A.autocorrelation hn))]
    with z hz
  exact (congrArg ENNReal.toReal hz).trans (ENNReal.toReal_ofReal (A.pos _))

theorem NoiseSet.block (D : NoiseSet d) (κ : Space d → ℝ) :
    blockColumn κ D.region = D.test κ := by
  ext w
  rw [blockColumn,spConv,NoiseSet.test,← integral_indicator D.meas]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ D.region <;> simp [hy]

theorem NoiseSet.spectral_pair (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    (∫ u, indicatorFT D.region u * conj (indicatorFT E.region u) ∂spectralLaw h) =
      (↑(∫ y in D.region, ∫ z in E.region, f (y-z)) : ℂ) := by
  rw [blockColumn_pair A hn ⟨E.meas,E.bound⟩ ⟨D.meas,D.bound⟩,D.block,E.block,
    NoiseSet.cross A hn]

theorem IsColored.test (H : IsColored ξ κ X) (hk : Measurable κ) (hs : SpatialFinite κ)
    (D : NoiseSet d) : TestIntegral ξ (D.test κ) (X D) :=
  ⟨D.test_meas hk,D.test_mem hk hs,H D⟩

theorem IsColored.covariance (H : IsColored ξ κ X) (hw : ξ.White) (A : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) (t s : ℝ≥0) :
    (∫ ω, X D t ω * X E s ω ∂P) =
      ξ.variance.toReal * min (t:ℝ) (s:ℝ) * ∫ y in D.region, ∫ z in E.region, f (y-z) := by
  have hX := H.test A.a.kernel.1 (spectral_local A.a A.b hn)
  rw [(hX D).pair (hX E) hw,NoiseSet.cross A hn]

theorem IsColored.martingale (H : IsColored ξ κ X) (hw : ξ.White) (A : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (D : NoiseSet d) :
    Martingale (X D) ξ.F P ∧ ∀ t, MemLp (X D t) 2 P := by
  have hX := H.test A.a.kernel.1 (spectral_local A.a A.b hn) D
  exact ⟨hX.martingale hw,hX.square hw⟩

theorem IsColored.covariation (H : IsColored ξ κ X) (hw : ξ.White) (A : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (D E : NoiseSet d) :
    Martingale (fun t ω => X D t ω * X E t ω -
      ξ.variance.toReal * (t:ℝ) * ∫ y in D.region, ∫ z in E.region, f (y-z)) ξ.F P := by
  rw [← NoiseSet.cross A hn D E]
  have hX := H.test A.a.kernel.1 (spectral_local A.a A.b hn)
  exact (hX D).cross_martingale (hX E) hw

end BJ2026
