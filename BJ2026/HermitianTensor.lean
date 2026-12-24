module

public import BJ2026.TensorTotal

/-!
# Real and imaginary parts relative to reflection of the spatial frequency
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

variable {Y : Lp ℂ 2 (dt.prod μ)}

open Complex
variable [Measure.IsNegInvariant μ]

theorem realFrequencyPart_ae (U : Lp ℂ 2 μ) :
    ⇑(realFrequencyPart U) =ᵐ[μ] fun x => (2:ℂ)⁻¹ * (U x + conj (U (-x))) := by
  filter_upwards [Lp.coeFn_smul (2:ℝ)⁻¹ (U + spaceConjugate μ U),
    Lp.coeFn_add U (spaceConjugate μ U),spaceConjugate_ae U] with x h₁ h₂ h₃
  simp only [realFrequencyPart,h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,Complex.real_smul,
    ofReal_inv,ofReal_ofNat]

theorem realFrequencyPart_hermitian (U : Lp ℂ 2 μ) :
    spatialHermitian (realFrequencyPart U) := by
  filter_upwards [realFrequencyPart_ae U,
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (realFrequencyPart_ae U)]
    with x h₁ h₂
  rw [h₂,h₁]
  simp [map_ofNat,add_comm]

theorem complexTensor_parts (a : Lp ℝ 2 dt) (U : Lp ℂ 2 μ) :
    complexTensor a U = complexTensor a (realFrequencyPart U) +
      I • complexTensor a (realFrequencyPart (-I • U)) := by
  let V := realFrequencyPart U
  let W := realFrequencyPart (-I • U)
  apply Lp.ext
  filter_upwards [complexTensor_ae a U,Lp.coeFn_add (complexTensor a V)
    (I • complexTensor a W),Lp.coeFn_smul I (complexTensor a W),
    complexTensor_ae a V,complexTensor_ae a W,
    Measure.quasiMeasurePreserving_snd.ae (realFrequencyPart_ae U),
    Measure.quasiMeasurePreserving_snd.ae (realFrequencyPart_ae (-I • U)),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul (-I) U),
    Measure.quasiMeasurePreserving_snd.ae
      ((Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (Lp.coeFn_smul (-I) U))]
    with p h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change complexTensor a U p = (complexTensor a V + I • complexTensor a W :
    Lp ℂ 2 (dt.prod μ)) p
  rw [h₀,h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄]
  simp only [V,W,h₅,h₆,h₇,h₈,Pi.smul_apply,smul_eq_mul,map_mul,map_neg,conj_I]
  generalize (↑(a p.1):ℂ) = r
  generalize U p.2 = s
  generalize conj (U (-p.2)) = t
  linear_combination (r * (s-t) / 2) * Complex.I_sq

theorem complexTensor_hermitian [SFinite μ] (a : Lp ℝ 2 dt) (hu : spatialHermitian U) :
    HermitianRep dt μ (complexTensor a U) := by
  refine HermitianRep.congr ?_ (complexTensor_ae a U).symm
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with p hp
  simp [reflectFreq,hp]

theorem tensor_hermitian_total [SigmaFinite μ] (hy : HermitianRep dt μ Y)
    (hz : ∀ a U, spatialHermitian U → ⟪complexTensor a U,Y⟫ = 0) : Y = 0 := by
  have he (a : Lp ℝ 2 dt) (U : Lp ℂ 2 μ) :
      inner ℂ (complexTensor a (realFrequencyPart U)) Y = 0 := by
    rw [hermitian_inner (complexTensor_hermitian a (realFrequencyPart_hermitian U)) hy,
      hz _ _ (realFrequencyPart_hermitian U),Complex.ofReal_zero]
  refine complexTensor_total fun a U => ?_
  rw [complexTensor_parts a U,inner_add_left,inner_smul_left,he,he,mul_zero,add_zero]

def smoothProduct (μ : Measure (Space d)) [μ.HasTemperateGrowth]
    (p : SmoothTime × RealSpaceTest d) :=
  complexTensor (timeTestLp p.1) (realSpaceVector μ p.2)

variable [μ.HasTemperateGrowth] [SigmaFinite μ]

theorem smoothProduct_hermitian (p : SmoothTime × RealSpaceTest d) :
    HermitianRep dt μ (smoothProduct μ p) :=
  complexTensor_hermitian _ (realSpaceVector_hermitian _)

theorem smoothProduct_total (hy : HermitianRep dt μ Y)
    (hz : ∀ p, ⟪smoothProduct μ p,Y⟫ = 0) : Y = 0 := by
  refine tensor_hermitian_total hy fun a U hu => ?_
  apply smooth_time_dense.induction_on (p := fun b => ⟪complexTensor b U,Y⟫ = 0) a
    (isClosed_eq ((complexTensor_cont_left U).inner continuous_const) continuous_const)
  intro b
  have h := (spatial_test_completion U).mpr hu
  exact (closure_minimal (t := {v | ⟪complexTensor (timeTestLp b) v,Y⟫ = 0})
    (by rintro _ ⟨φ,rfl⟩; exact hz (b,φ))
    (isClosed_eq ((complexTensor_cont_right _).inner continuous_const) continuous_const)) h

theorem smoothProduct_completion (Y : Lp ℂ 2 (dt.prod μ)) :
    Y ∈ closedSpan (smoothProduct μ) ↔ HermitianRep dt μ Y := by
  let K := closedSpan (smoothProduct μ)
  have hg := smoothProduct_hermitian (μ := μ)
  refine ⟨hermitian_span hg,fun hy => ?_⟩
  have hk : K.starProjection Y ∈ K := (K.orthogonalProjectionOnto Y).property
  have hp := hermitian_span hg hk
  have he : HermitianRep dt μ ⇑(Y-K.starProjection Y : Lp ℂ 2 (dt.prod μ)) := by
    rw [hermitian_iff] at hy hp ⊢
    rw [map_sub,map_sub,hy,hp]
  have e := smoothProduct_total he (fun i => (Submodule.mem_orthogonal K _).mp
    (Submodule.sub_starProjection_mem_orthogonal Y) _ (generator_mem _ i))
  exact (sub_eq_zero.mp e).symm ▸ hk

end BJ2026
