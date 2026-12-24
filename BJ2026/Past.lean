module

public import BJ2026.ItoClosure
public import BJ2026.Density

/-!
# Products measurable in the past

The past at time t is represented by products with all arguments at
times at most t. Multiplication by a future indicator is continuous as
a map from L² of probability to L² of probability times intensity.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

theorem norm_tensorPair (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) :
    ‖tensorPair u v‖ = ‖u‖ * ‖v‖ := by
  have h := inner_tensorPair u u v v
  simp only [real_inner_self_eq_norm_sq,← mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

def tensorLeft (v : Lp ℝ 2 ν) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  LinearMap.mkContinuous {
    toFun := fun u => tensorPair u v
    map_add' := by
      intro u w
      apply Lp.ext
      filter_upwards [tensorPair_ae (u+w) v,Lp.coeFn_add (tensorPair u v) (tensorPair w v),
        tensorPair_ae u v,tensorPair_ae w v,
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u w)] with z hz he hu hw ha
      simp only [hz,he,Pi.add_apply,hu,hw,ha,add_mul]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [tensorPair_ae (c • u) v,Lp.coeFn_smul c (tensorPair u v),tensorPair_ae u v,
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c u)] with z hz he hu ha
      simp only [hz,he,Pi.smul_apply,hu,ha,smul_eq_mul,mul_assoc,RingHom.id_apply] }
    ‖v‖ (by intro u; exact (norm_tensorPair u v).trans_le (mul_comm _ _).le)

omit [SFinite μ] [SFinite ν] in
theorem tensorIndicator {A : Set α} {B : Set β} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hf : μ A ≠ ∞) (hg : ν B ≠ ∞) (hp : μ.prod ν (A ×ˢ B) ≠ ∞) :
    tensorPair (indicatorConstLp 2 ha hf (1:ℝ)) (indicatorConstLp 2 hb hg (1:ℝ)) =
      indicatorConstLp 2 (ha.prod hb) hp (1:ℝ) := by
  apply Lp.ext
  let u := indicatorConstLp 2 ha hf (1:ℝ)
  let v := indicatorConstLp 2 hb hg (1:ℝ)
  have h₁ : ⇑u =ᵐ[μ] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have h₂ : ⇑v =ᵐ[ν] B.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  filter_upwards [tensorPair_ae u v,Measure.quasiMeasurePreserving_fst.ae h₁,
    Measure.quasiMeasurePreserving_snd.ae h₂,
    indicatorConstLp_coeFn (p := 2) (hs := ha.prod hb) (hμs := hp) (c := (1:ℝ))]
    with z hz hu hv he
  change tensorPair u v z = _
  rw [hz,hu,hv,he]
  by_cases x : z.1 ∈ A <;> by_cases y : z.2 ∈ B <;> simp [x,y]

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {t : ℝ≥0}

structure PastBox (ξ : Noise d P) (t : ℝ≥0) where
  n : ℕ
  box : TimeBox ξ n
  past : box.Before t

abbrev pastSpan (ξ : Noise d P) (t : ℝ≥0) :=
  closedSpan (fun p : PastBox ξ t => p.box.value)

theorem past_generator {n : ℕ} {A : TimeBox ξ n} (h : A.Before t) : A.value ∈ pastSpan ξ t :=
  generator_mem (fun p : PastBox ξ t => p.box.value) ⟨n,A,h⟩

theorem past_in_scalar (ξ : Noise d P) (t : ℝ≥0) : pastSpan ξ t ≤ scalarSpace ξ :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
    rintro _ ⟨p,rfl⟩; exact (scalarSystem ξ).total_gen p.n p.box)) (scalarSystem ξ).total_closed

theorem past_tensor (B : MarkCell ξ) {U : Lp ℝ 2 P} (h : U ∈ pastSpan ξ B.start) :
    tensorPair U B.vector ∈ predictableSpan ξ := by
  let _ := ξ.isProbability
  refine span_map (tensorLeft B.vector) (Submodule.isClosed_topologicalClosure _) ?_ h
  intro p
  exact generator_mem (MarkStep.input (ξ := ξ)) ⟨p.n,p.box,B,p.past⟩

end BJ2026
