module

public import BJ2026.FourierDilation
public import BJ2026.SpatialRepresentative
public import BJ2026.Dalang

/-!
# Scaling a spatial covariance by the square of the noise amplitude
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
    {G : Kernel ℝ (Space d)} {κ k : Space d → ℝ} {h : Space d → ℂ}
    {a : ST d} {θ η : ℝ} {f g : ST d → ℝ}

theorem tempered.scale_real {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] {u : Space d → E} (hu : tempered u) (c : ℝ) :
    tempered (c • u) := by
  obtain ⟨hm,l,hl,hi⟩ := hu
  refine ⟨hm.const_smul c,l,hl,?_⟩
  simpa only [Pi.smul_apply,norm_smul,mul_left_comm _ ‖c‖] using hi.const_mul ‖c‖

theorem SpectralPair.amplitude (A : SpectralPair κ h) (c : ℝ) :
    SpectralPair (c • κ) (c • h) := by
  refine ⟨A.kernel.scale_real c,A.symbol.scale_real c,?_⟩
  rw [show c • h = (fun y => (c:ℂ)*h y) by funext y; rw [Pi.smul_apply,Complex.real_smul]]
  simpa only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul] using
    A.eq.mul (c:ℂ)

theorem A1.amplitude (A : A1 κ h k) (c : ℝ) :
    A1 (c • κ) (c • h) (c^2 • k) := by
  have he (x : Space d) : ‖(c • h) x‖^2 = c^2 * ‖h x‖^2 := by
    rw [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine ⟨A.a.amplitude c,?_,?_,fun x => mul_nonneg (sq_nonneg c) (A.pos x)⟩
  · simp_rw [he]
    exact A.b.scale_real (c^2)
  · simp_rw [he,Complex.ofReal_mul]
    exact A.c.amplitude (c^2)

theorem A2.amplitude (B : A2 κ h k) (hc : 0 ≤ θ) :
    A2 (θ • κ) (θ • h) (θ^2 • k) := by
  refine ⟨fun x => mul_nonneg hc (B.nonneg x),fun x => ?_,fun x => ?_,
    fun x hx => (B.kernel_cont x hx).const_smul _,fun x hx => (B.cov_cont x hx).const_smul _,
    fun x => ?_⟩
  · simp only [Pi.smul_apply,B.even x]
  · rw [Pi.smul_apply,Complex.real_smul]
    exact (onPositiveAxis.real hc).mul (B.spectral x)
  · simp only [Pi.smul_apply,B.cov_even x]

theorem symbolDensity_amplitude (h : Space d → ℂ) (c : ℝ) (x : Space d) :
    symbolDensity (c • h) x = ENNReal.ofReal (c^2) * symbolDensity h x := by
  rw [symbolDensity,symbolDensity,Pi.smul_apply,eNorm_smul,
    ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le,ENNReal.rpow_two,ofReal_sq]

theorem spectralLaw_amplitude (h : Space d → ℂ) (c : ℝ) :
    spectralLaw (c • h) = ENNReal.ofReal (c^2) • spectralLaw h := by
  ext B hB
  rw [spectralLaw,spectralLaw,withDensity_apply _ hB,smul_apply,withDensity_apply _ hB]
  simp_rw [symbolDensity_amplitude]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem Dalang.amplitude (D : Dalang h) (c : ℝ) : Dalang (c • h) := by
  refine ⟨D.meas.const_smul c,?_⟩
  simp_rw [symbolDensity_amplitude,mul_left_comm _ (ENNReal.ofReal (c^2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.finite

end BJ2026
