module

public import BJ2026.PairProducts

/-!
# Two-particle energy and the relative-coordinate potential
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

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

open LineDeriv
variable {D : Fin d → Space d → ℝ} {i : Fin d}

variable {K R U₁ U₂ : PairSpace d → ℝ} {A B : Fin d → PairSpace d → ℝ}
  {p p' : PairSpace d} {Φ : 𝓢(PairSpace d,ℂ)}

variable {D' : Fin d → Space d → ℝ} {k' : Space d → ℝ} {W₀ : PairSpace d → ℝ}

/-- All normalized scores with the full weak gradient in the two variables. -/
def pairValues (W : PairSpace d → ℝ) : Set ℝ :=
  {r | ∃ K A B, PairH1 K A B ∧ (∫ z, K z ^ 2) = 1 ∧
    r = (∫ z, W z * K z ^ 2) - (∫ z, pairGradSq A B z) / 2}

/-- The two-particle variational constant of Section 7. -/
def twoParticleEnergy (f : Space d → ℝ) :=
  sSup (pairValues (fun z => f (z.1-z.2)))

theorem pairValues_rotate_le (W : PairSpace d → ℝ) :
    pairValues W ⊆ pairValues (W ∘ pairTransform d) := by
  rintro _ ⟨K,A,B,H,hk,rfl⟩
  refine ⟨_,_,_,H.rotate,(pairMass_rotate K).trans hk,?_⟩
  rw [pairGrad_integral]
  exact congrArg (fun a => a - (∫ z, pairGradSq A B z) / 2)
    ((pairTransform_volume d).integral_comp (pairTransform d).toHomeomorph.measurableEmbedding
      (fun z => W z * K z ^ 2)).symm

theorem pairValues_rotate (W : PairSpace d → ℝ) :
    pairValues W = pairValues (W ∘ pairTransform d) := by
  refine Set.Subset.antisymm (pairValues_rotate_le W) ?_
  have he : (W ∘ pairTransform d) ∘ pairTransform d = W := by
    ext z
    simp [pairTransform_inv]
  simpa only [he] using pairValues_rotate_le (W ∘ pairTransform d)

theorem pairValues_congr {V : PairSpace d → ℝ} (he : W₀ =ᵐ[volume] V) :
    pairValues W₀ = pairValues V := by
  have he' (K : PairSpace d → ℝ) : (∫ z, W₀ z * K z ^ 2) = ∫ z, V z * K z ^ 2 :=
    integral_congr_ae (he.mono fun _ hz => by simp only [hz])
  simp only [pairValues,he']

theorem relative_values (H : SpatialHomogeneity f a) (q : ℝ) :
    pairValues (fun z : PairSpace d => q * f (z.1-z.2)) =
      pairValues (fun z : PairSpace d => q * (Real.sqrt 2)^(-a) * f z.1) := by
  rw [pairValues_rotate]
  refine pairValues_congr ?_
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (H (Real.sqrt 2) (by positivity))] with z hz
  simp only [Function.comp_apply,pairTransform_diff,hz,mul_assoc]

theorem product_score (H : RealH1 k D) (U : RealH1 k' D') (hk : (∫ x, k x ^ 2) = 1)
    (hu : (∫ x, k' x ^ 2) = 1) (f : Space d → ℝ) :
    (∫ x, f x * k x ^ 2) - (∫ x, gradSq D x) / 2 - (∫ y, gradSq D' y) / 2 ∈
      pairValues (fun z => f z.1) := by
  refine ⟨_,_,_,H.product U,by rw [productState_norm,hk,hu,one_mul],?_⟩
  rw [productState_potential,productState_kinetic H U,hk,hu]
  ring

theorem pairValues_nonempty (f : Space d → ℝ) :
    (pairValues (fun z : PairSpace d => f z.1)).Nonempty := by
  obtain ⟨k,ψ,T⟩ := sobolevUnit_exists d
  obtain ⟨D,H⟩ := T.realH1
  have hk := (testMass_eq H.meas).symm.trans T.unit
  exact ⟨_,product_score H H hk hk f⟩

theorem relative_lower (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : r ∈ upperBounds (pairValues (fun z : PairSpace d => f z.1))) :
    r ∈ upperBounds (energyValues f) := by
  rw [← physicalValues_eq hf hn]
  rintro _ ⟨k,D,H,hk,rfl⟩
  obtain ⟨k',ψ,T⟩ := sobolevUnit_exists d
  have e (t : ℝ) (ht : 0 < t) :
      (∫ x, f x * k x ^ 2) - (∫ x, gradSq D x) / 2 - t^2 * dirichlet ψ / 2 ≤ r := by
    obtain ⟨D',U⟩ := (T.rescale ht).realH1
    rw [← T.kinetic_rescale ht,U.dirichlet_eq (T.rescale ht).toSobolevTest]
    exact hb (product_score H U hk ((testMass_eq U.meas).symm.trans (T.rescale ht).unit) _)
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (((ht.pow 2).mul_const (dirichlet ψ)).div_const 2).const_sub
    ((∫ x, f x * k x ^ 2) - (∫ x, gradSq D x) / 2)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,sub_zero] at hl
  exact le_of_tendsto hl (Eventually.of_forall fun n => e _ (by dsimp [t]; positivity))

end BJ2026
