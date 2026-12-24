module

public import BJ2026.DeterministicWindow

/-!
# The two deterministic integrals as bounded real operators on the spectral quotient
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

theorem scaled_realization {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace E] [CompleteSpace G]
    {u : ι → E} {v : ι → G} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ⟪v i,v j⟫ = c * ⟪u i,u j⟫) :
    ∃ T : E →L[ℝ] G, ‖T‖ ≤ Real.sqrt c ∧ (∀ i, T (u i) = v i) ∧
      ∀ x ∈ closedSpan u, ‖T x‖ = Real.sqrt c * ‖x‖ := by
  rcases hc.eq_or_lt with hc|hc
  · subst c
    refine ⟨0,by simp,fun i => ?_,by simp⟩
    exact (inner_self_eq_zero.mp ((h i i).trans (zero_mul _))).symm
  let H : Gram u v c := ⟨hc,h⟩
  refine ⟨H.realize,H.realize.opNorm_le_bound (Real.sqrt_nonneg _) (fun x => ?_),
    H.realize_generator,fun _ hx => H.realize_norm hx⟩
  have hx : (closedSpan u).starProjection x ∈ closedSpan u :=
    ((closedSpan u).orthogonalProjectionOnto x).property
  rw [← H.realize_project x,H.realize_norm hx]
  exact mul_le_mul_of_nonneg_left ((closedSpan u).norm_starProjection_apply_le x)
    (Real.sqrt_nonneg _)

theorem spectral_inner {A : Type*} [MeasurableSpace A] {ν : Measure A}
    (U V : Lp ℂ 2 ν) : ⟪U,V⟫ = (∫ z, U z * conj (V z) ∂ν).re := by
  rw [real_inner_comm,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) V U)

theorem RealDeterministic.gram {U V : Lp ℂ 2 (dt.prod (spectralLaw h))}
    (hx : RealDeterministic ξ h U X) (hy : RealDeterministic ξ h V Y)
    (hw : ξ.White) (hh : Measurable h) :
    ⟪(hx.square hw).toLp _,(hy.square hw).toLp _⟫ = ξ.variance.toReal * ⟪U,V⟫ := by
  have he := colored_test_pair hw hh hx hy
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at he
  rw [inner_toLp,spectral_inner,integral_prod _ (complex_pair_integrable
    (Lp.memLp U) (Lp.memLp V)),← Complex.re_ofReal_mul,← he,Complex.ofReal_re]

theorem SpatialColored.square (hk : SpatialColored ξ h a K) (hw : ξ.White) (t : ℝ≥0) :
    MemLp (K t) 2 P := (hk.atTime t).square hw

theorem SpatialColored.gram {U V : Lp ℂ 2 (spectralLaw h)}
    (hk : SpatialColored ξ h U K) (hr : SpatialColored ξ h V R)
    (hw : ξ.White) (hh : Measurable h) (t : ℝ≥0) :
    ⟪(hk.square hw t).toLp _,(hr.square hw t).toLp _⟫ =
      ξ.variance.toReal * (t:ℝ) * ⟪U,V⟫ := by
  rw [inner_toLp,spectral_inner]
  obtain ⟨l,hl,ht⟩ := hk
  obtain ⟨k,hk,hs⟩ := hr
  have e := hs.inner ht (complexify_lp.mpr hk.mem) (complexify_lp.mpr hl.mem)
  rw [spectralLaw_pair hh] at e
  rw [hl.pair hk hw,min_self,← e]
  simp only [complexify,Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_re]

end BJ2026
