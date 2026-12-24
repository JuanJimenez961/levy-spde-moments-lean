module

public import BJ2026.TestFrequencyDense

/-!
# The spatial completion of real tests is the Hermitian subspace
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology ContDiff
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {μ : Measure (Space d)} {U V : Lp ℂ 2 μ}
    {Φ : ST d → ℂ}

abbrev RealSpaceTest (d : ℕ) :=
  {φ : SmoothSpace d // ∀ x, conj (φ.val x) = φ.val x}

def realSpaceTest (φ : SmoothSpace d) : RealSpaceTest d := by
  let ψ := (2:ℂ)⁻¹ • (φ.val + barTest φ.val)
  have hb : HasCompactSupport ⇑(barTest φ.val) :=
    φ.property.comp_left (g := fun z : ℂ => conj z) (map_zero _)
  have hc : HasCompactSupport ⇑ψ :=
    (φ.property.add hb).comp_left (g := fun z : ℂ => (2:ℂ)⁻¹ • z) (smul_zero _)
  refine ⟨⟨ψ,hc⟩,fun x => ?_⟩
  change conj ((2:ℂ)⁻¹ * (φ.val x + conj (φ.val x))) = _
  simp [ψ,add_comm,map_ofNat,mul_add]

theorem realSpaceTest_fourier (φ : SmoothSpace d) (x : Space d) :
    𝓕 (realSpaceTest φ).val.val x = (2:ℂ)⁻¹ * (𝓕 φ.val x + conj (𝓕 φ.val (-x))) := by
  have e := inv_bar φ.val (-x)
  rw [fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,← fourier_coe] at e
  change 𝓕 ((2:ℂ)⁻¹ • (φ.val + barTest φ.val)) x = _
  rw [fourier_smul,FourierAdd.fourier_add]
  simp [e,mul_add]

def realSpaceVector (μ : Measure (Space d)) [μ.HasTemperateGrowth] (φ : RealSpaceTest d) :=
  spaceTestLp μ φ.val

def spaceConjugate (μ : Measure (Space d)) [Measure.IsNegInvariant μ] :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ (Measure.measurePreserving_neg μ)).toContinuousLinearMap

def spatialHermitian (U : Lp ℂ 2 μ) := ∀ᵐ x ∂μ, U (-x) = conj (U x)

variable [Measure.IsNegInvariant μ]

theorem spaceConjugate_ae (U : Lp ℂ 2 μ) :
    ⇑(spaceConjugate μ U) =ᵐ[μ] fun x => conj (U (-x)) := by
  let V := Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg μ) U
  have he : ⇑V =ᵐ[μ] fun x => U (-x) :=
    Lp.coeFn_compMeasurePreserving U (Measure.measurePreserving_neg μ)
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp V,he] with x hx hv
  exact hx.trans (congrArg (fun t : ℂ => conj t) hv)

theorem spatialHermitian_iff (U : Lp ℂ 2 μ) :
    spatialHermitian U ↔ spaceConjugate μ U = U := by
  have e := spaceConjugate_ae U
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [e,h] with x hx h
    rw [hx,h,starRingEnd_self_apply]
  · intro h
    rw [h] at e
    filter_upwards [e] with x hx
    rw [hx,starRingEnd_self_apply]

def realFrequencyPart (U : Lp ℂ 2 μ) := (2:ℝ)⁻¹ • (U + spaceConjugate μ U)

theorem realFrequencyPart_cont : Continuous (realFrequencyPart (μ := μ)) :=
  (continuous_const (y := (2:ℝ)⁻¹)).smul (continuous_id.add (spaceConjugate μ).continuous)

theorem realFrequencyPart_fix (h : spatialHermitian U) : realFrequencyPart U = U := by
  rw [realFrequencyPart,(spatialHermitian_iff U).mp h,← two_smul ℝ U,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

variable [μ.HasTemperateGrowth]

theorem realFrequencyPart_test (φ : SmoothSpace d) :
    realFrequencyPart (spaceTestLp μ φ) = realSpaceVector μ (realSpaceTest φ) := by
  let v := spaceTestLp μ φ
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (2:ℝ)⁻¹ (v + spaceConjugate μ v),
    Lp.coeFn_add v (spaceConjugate μ v),spaceConjugate_ae v,spaceTestLp_ae (μ := μ) φ,
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (spaceTestLp_ae (μ := μ) φ),
    spaceTestLp_ae (μ := μ) (realSpaceTest φ).val] with x h₁ h₂ h₃ h₄ h₅ h₆
  change ((2:ℝ)⁻¹ • (v + spaceConjugate μ v) : Lp ℂ 2 μ) x =
    spaceTestLp μ (realSpaceTest φ).val x
  rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,h₆,realSpaceTest_fourier]
  simp only [v,h₄,h₅,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem realSpaceVector_hermitian (φ : RealSpaceTest d) :
    spatialHermitian (realSpaceVector μ φ) := by
  have he := spaceTestLp_ae (μ := μ) φ.val
  filter_upwards [he,(Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae he]
    with x h₁ h₂
  exact h₂.trans ((real_schwartz_hermitian φ.property x).trans (congrArg _ h₁.symm))

theorem spatial_test_completion (U : Lp ℂ 2 μ) :
    U ∈ closure (range (realSpaceVector μ)) ↔ spatialHermitian U := by
  constructor
  · intro hu
    rw [spatialHermitian_iff]
    exact closure_minimal (s := range (realSpaceVector μ))
      (t := {V | spaceConjugate μ V = V})
      (by rintro _ ⟨φ,rfl⟩; exact (spatialHermitian_iff _).mp (realSpaceVector_hermitian φ))
      (isClosed_eq (spaceConjugate μ).continuous continuous_id) hu
  · intro h
    rw [← realFrequencyPart_fix h]
    refine closure_mono ?_ (image_closure_subset_closure_image realFrequencyPart_cont
      ⟨U,smooth_frequency_dense μ U,rfl⟩)
    rintro _ ⟨_,⟨φ,rfl⟩,rfl⟩
    exact ⟨realSpaceTest φ,(realFrequencyPart_test φ).symm⟩

end BJ2026
