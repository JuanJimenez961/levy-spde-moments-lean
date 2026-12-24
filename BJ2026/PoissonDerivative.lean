module

public import BJ2026.Expansion

/-!
# Malliavin derivative and Skorohod integral on Poisson L²

All adjoint pairings in this file are genuine L² inner products. The
derivative is specified up to null sets for the product of probability
and intensity. The convergence condition on its series is part of its
domain. The divergence is defined first by duality.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {X Y : Lp ℝ 2 P} {V : Lp ℝ 2 (P.prod ξ.intensity)}

structure MalliavinDomain (ξ : Noise d P) (X : Lp ℝ 2 P) : Prop where
  mem : X ∈ scalarSpace ξ
  coeff : InDomD (scalarKernels ξ X)

/-- Defined on MalliavinDomain. -/
def mallDerivative (ξ : Noise d P) (X : Lp ℝ 2 P) :=
  expandField ξ (mallD (scalarKernels ξ X))

theorem MalliavinDomain.derivative (h : MalliavinDomain ξ X) :
    InMarkedChaos (mallD (scalarKernels ξ X)) :=
  (mallD_domain (inChaos_coeff ξ X)).mp h.coeff

theorem MalliavinDomain.hasSum (h : MalliavinDomain ξ X) :
    HasSum (fun n : ℕ => (n+1:ℝ) • markedMultiple ξ n (scalarKernels ξ X (n+1)))
      (mallDerivative ξ X) := by
  simpa only [mallD,map_smul,mallDerivative] using expandField_converges h.derivative

theorem MalliavinDomain.norm (h : MalliavinDomain ξ X) :
    ‖mallDerivative ξ X‖^2 = ∑' n : ℕ, (n:ℝ) * factorialWeight n *
      ‖scalarKernels ξ X n‖^2 := by
  rw [mallDerivative,poisson_field_parseval (expandField_mem h.derivative),
    kernels_expandField h.derivative,mallD_norm h.coeff]
  simp only [diffSq,chaosSq,mul_assoc]

theorem domain_expand {f : Chaos ξ.intensity} (hf : InDomD f) :
    MalliavinDomain ξ (expand ξ f) :=
  ⟨expand_mem hf.toInChaos,by rw [kernels_expand hf.toInChaos]; exact hf⟩

/-- The divergence graph in L² of the completed Poisson space. -/
structure Skorohod (ξ : Noise d P) (V : Lp ℝ 2 (P.prod ξ.intensity)) (Y : Lp ℝ 2 P) : Prop where
  field : V ∈ fieldSpace ξ
  value : Y ∈ scalarSpace ξ
  duality : ∀ X, MalliavinDomain ξ X → ⟪X,Y⟫ = ⟪mallDerivative ξ X,V⟫

theorem derivative_pair (h : MalliavinDomain ξ X) (V : Lp ℝ 2 (P.prod ξ.intensity)) :
    ⟪mallDerivative ξ X,V⟫ = markedPair (mallD (scalarKernels ξ X)) (fieldKernels ξ V) := by
  rw [mallDerivative,poisson_field_pair (expandField_mem h.derivative),
    kernels_expandField h.derivative]

theorem Skorohod.kernels (h : Skorohod ξ V Y) :
    IsDivergence (fieldKernels ξ V) (scalarKernels ξ Y) := by
  refine ⟨inMarked_coeff ξ V,inChaos_coeff ξ Y,fun f hf => ?_⟩
  have hx := domain_expand hf
  have e := h.duality _ hx
  rw [poisson_pair hx.mem,derivative_pair hx,kernels_expand hf.toInChaos] at e
  exact e

theorem skorohod_of_kernels (hv : V ∈ fieldSpace ξ) (hy : Y ∈ scalarSpace ξ)
    (h : IsDivergence (fieldKernels ξ V) (scalarKernels ξ Y)) : Skorohod ξ V Y := by
  refine ⟨hv,hy,fun X hx => ?_⟩
  rw [poisson_pair hx.mem,derivative_pair hx]
  exact h.duality _ hx.coeff

theorem Skorohod.unique (h : Skorohod ξ V X) (g : Skorohod ξ V Y) : X = Y :=
  (scalarSystem ξ).coefficient_unique h.value g.value
    (fun n => congrFun (h.kernels.unique g.kernels) n)

/-- Lemma 7.1, for L² random variables. -/
theorem divergence_domain (hv : V ∈ fieldSpace ξ) :
    (∃ Y, Skorohod ξ V Y) ↔ Summable (fun n => factorialWeight (n+1) *
      ‖sym (fieldKernels ξ V n)‖^2) := by
  have hf := inMarked_coeff ξ V
  constructor
  · rintro ⟨Y,hy⟩
    exact (divergenceChaos hf).mp ⟨_,hy.kernels⟩
  · intro hs
    have h := creation_divergence hf hs
    refine ⟨_,skorohod_of_kernels hv (expand_mem h.value) ?_⟩
    rw [kernels_expand h.value]
    exact h

theorem Skorohod.series (h : Skorohod ξ V Y) :
    HasSum (fun n => multiple ξ (n+1) (sym (fieldKernels ξ V n))) Y := by
  have H := poisson_expansion h.value
  rw [h.kernels.eq_creation] at H
  have e := (hasSum_nat_add_iff' 1).mpr H
  simpa only [Finset.sum_range_one,map_zero,sub_zero,creation] using e

theorem Skorohod.closed {ι : Type*} {l : Filter ι} [l.NeBot]
    {V' : ι → Lp ℝ 2 (P.prod ξ.intensity)} {Y' : ι → Lp ℝ 2 P}
    (h : ∀ᶠ i in l, Skorohod ξ (V' i) (Y' i))
    (hv : Tendsto V' l (𝓝 V)) (hy : Tendsto Y' l (𝓝 Y)) : Skorohod ξ V Y := by
  refine ⟨(fieldSystem ξ).total_closed.mem_of_tendsto hv (h.mono fun _ hi => hi.field),
    (scalarSystem ξ).total_closed.mem_of_tendsto hy (h.mono fun _ hi => hi.value),fun X hx => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner hy)
    (tendsto_const_nhds.inner hv) (h.mono fun _ hi => hi.duality X hx)

theorem derivative_graph (hx : X ∈ scalarSpace ξ) (hv : V ∈ fieldSpace ξ) :
    (MalliavinDomain ξ X ∧ mallDerivative ξ X = V) ↔
    ∀ n : ℕ, fieldCoefficient ξ n V = (n+1:ℝ) • coefficient ξ (n+1) X := by
  constructor
  · rintro ⟨h,rfl⟩ n
    exact congrFun (kernels_expandField h.derivative) n
  · intro he
    have h : fieldKernels ξ V = mallD (scalarKernels ξ X) := funext he
    refine ⟨⟨hx,(mallD_domain (inChaos_coeff ξ X)).mpr (h ▸ inMarked_coeff ξ V)⟩,?_⟩
    rw [mallDerivative,← h]
    exact (poisson_field_expansion hv).tsum_eq

theorem derivative_closed {ι : Type*} {l : Filter ι} [l.NeBot]
    {X' : ι → Lp ℝ 2 P} (h : ∀ᶠ i in l, MalliavinDomain ξ (X' i))
    (hx : Tendsto X' l (𝓝 X))
    (hv : Tendsto (fun i => mallDerivative ξ (X' i)) l (𝓝 V)) :
    MalliavinDomain ξ X ∧ mallDerivative ξ X = V := by
  have hm := (scalarSystem ξ).total_closed.mem_of_tendsto hx (h.mono fun _ hi => hi.mem)
  have hd := (fieldSystem ξ).total_closed.mem_of_tendsto hv
    (h.mono fun _ hi => expandField_mem hi.derivative)
  apply (derivative_graph hm hd).mpr
  intro n
  exact tendsto_nhds_unique_of_eventuallyEq
    (((fieldCoefficient ξ n).continuous.tendsto _).comp hv)
    ((((coefficient ξ (n+1)).continuous.tendsto _).comp hx).const_smul (n+1:ℝ))
    (h.mono fun _ hi => congrFun (kernels_expandField hi.derivative) n)

theorem derivative_domain_iff (hx : X ∈ scalarSpace ξ) :
    MalliavinDomain ξ X ↔
      Summable (fun n : ℕ => (n+1:ℝ) • markedMultiple ξ n (scalarKernels ξ X (n+1))) := by
  refine ⟨fun h => h.hasSum.summable,fun hs => ?_⟩
  have h : Summable (fun n => markedMultiple ξ n (mallD (scalarKernels ξ X) n)) := by
    simpa only [mallD,map_smul] using hs
  have hp (n : ℕ) : PastSymmetric (mallD (scalarKernels ξ X) n) := by
    intro σ _
    rw [mallD,map_smul,(inChaos_coeff ξ X).symmetric _ σ]
  have he : fieldKernels ξ (expandField ξ (mallD (scalarKernels ξ X))) =
      mallD (scalarKernels ξ X) :=
    funext ((fieldSystem ξ).recover (f := mallD (scalarKernels ξ X))
      (fun n => past_dense (hp n)) h.hasSum)
  refine ⟨hx,(mallD_domain (inChaos_coeff ξ X)).mpr ?_⟩
  rw [← he]
  exact inMarked_coeff _ _

end BJ2026
