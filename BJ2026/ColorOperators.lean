module

public import BJ2026.ColorGram

/-!
# The space-time isometry and the square-root time bound in Section 2
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {μ : Measure (Space d)} {U V : Lp ℂ 2 μ}
    {Φ : ST d → ℂ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {X Y : Ω → ℝ} {Z : Ω → ℂ} {a b u : Space d → ℂ} {g : Space d → ℝ}
    {F H : ST d → ℂ} {K R : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

abbrev timeSpectrum (h : Space d → ℂ) := Lp ℂ 2 (dt.prod (spectralLaw h))
abbrev spaceSpectrum (h : Space d → ℂ) := Lp ℂ 2 (spectralLaw h)

/-- The variance is displayed outside the L² norm in the Lean coordinates. -/
theorem deterministic_operator (hw : ξ.White) (B : SpectralPair κ h) :
    ∃ T : timeSpectrum h →L[ℝ] Lp ℝ 2 P, ‖T‖ ≤ Real.sqrt ξ.variance.toReal ∧
      ∀ U : timeSpectrum h, HermitianRep dt (spectralLaw h) U →
        ‖T U‖ = Real.sqrt ξ.variance.toReal * ‖U‖ ∧
        ∃ X, RealDeterministic ξ h U X ∧ ⇑(T U) =ᵐ[P] X := by
  let S := {U : timeSpectrum h // HermitianRep dt (spectralLaw h) U}
  have ex (i : S) := realDeterministic_exists hw B (Lp.stronglyMeasurable i.val).measurable
    (Lp.memLp _) i.property
  choose X hx using ex
  let v (i : S) := ((hx i).square hw).toLp _
  have e (i j : S) : ⟪v i,v j⟫ = ξ.variance.toReal * ⟪i.val,j.val⟫ :=
    (hx i).gram (hx j) hw B.symbol.1
  obtain ⟨T,ht,hv,hn⟩ := scaled_realization ENNReal.toReal_nonneg e
  refine ⟨T,ht,fun U hu => ?_⟩
  let i : S := ⟨U,hu⟩
  refine ⟨hn _ (generator_mem _ i),X i,hx i,?_⟩
  change ⇑(T i.val) =ᵐ[P] X i
  rw [hv]
  exact ((hx i).square hw).coeFn_toLp

/-- One process for each spatial representative and one continuous linear map
at each time, including time zero. -/
theorem fixed_time_operator (hw : ξ.White) (B : SpectralPair κ h) :
    ∃ T : ℝ≥0 → spaceSpectrum h →L[ℝ] Lp ℝ 2 P,
      (∀ t, ‖T t‖ ≤ Real.sqrt (t:ℝ) * Real.sqrt ξ.variance.toReal) ∧
      ∀ U : spaceSpectrum h, spatialHermitian U →
        ∃ K, SpatialColored ξ h U K ∧ ∀ t, ⇑(T t U) =ᵐ[P] K t ∧
          ‖T t U‖ = Real.sqrt (t:ℝ) * (Real.sqrt ξ.variance.toReal * ‖U‖) := by
  let S := {U : spaceSpectrum h // spatialHermitian U}
  have ex (i : S) := spatialColored_exists hw B (Lp.stronglyMeasurable i.val).measurable
    (Lp.memLp _) i.property
  choose K hk using ex
  let v (t) (i : S) := ((hk i).square hw t).toLp _
  have e (t) (i j : S) : ⟪v t i,v t j⟫ =
      ξ.variance.toReal * (t:ℝ) * ⟪i.val,j.val⟫ := (hk i).gram (hk j) hw B.symbol.1 t
  choose T ht hv hn using fun t : ℝ≥0 =>
    scaled_realization (mul_nonneg ENNReal.toReal_nonneg t.coe_nonneg) (e t)
  have hs (t : ℝ≥0) : Real.sqrt (ξ.variance.toReal * (t:ℝ)) =
      Real.sqrt (t:ℝ) * Real.sqrt ξ.variance.toReal := by
    rw [mul_comm,Real.sqrt_mul t.coe_nonneg]
  refine ⟨T,fun t => (ht t).trans_eq (hs t),fun U hu => ?_⟩
  let i : S := ⟨U,hu⟩
  refine ⟨K i,hk i,fun t => ⟨?_,?_⟩⟩
  · change ⇑(T t i.val) =ᵐ[P] K i t
    rw [hv]
    exact ((hk i).square hw t).coeFn_toLp
  · rw [hn t U (generator_mem _ i),hs,mul_assoc]

end BJ2026
