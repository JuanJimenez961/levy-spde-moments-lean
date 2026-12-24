module

public import BJ2026.PathEvaluation

/-!
# Replacing an independent Brownian motion by a copy on a product space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  {d : ℕ} {ξ : Noise d P} {D : Set (ST d)}

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}

variable [IsProbabilityMeasure P]

theorem clock_transfer {α δ : Type*} [MeasurableSpace α] [MeasurableSpace δ] {Z : Ω → α}
    (hb : IsBrownianReal B P) (hz : AEMeasurable Z P)
    (hi : IndepFun Z (fun ω t => B t ω) P)
    (F : α × (TimeSamples → ℝ) → δ) (hf : Measurable F)
    (G : α → Ω → δ) (he : ∀ ω, Continuous (fun t => B t ω) →
      ∀ x, F (x,pathSamples B ω) = G x ω) :
    P.map (fun ω => G (Z ω) ω) = (P.prod P).map (fun q => G (Z q.1) q.2) := by
  have hs := pathSamples_aemeasurable hb.toIsPreBrownianReal
  have mh : Measurable (fun (g : ℝ≥0 → ℝ) (i : TimeSamples) => g i.2) :=
    Measurable.of_eval (fun i => measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) i.2)
  have hin : IndepFun Z (pathSamples B) P := hi.comp measurable_id mh
  have h := hin.map_prod_eq_prod_map_map hz hs
  rw [Measure.map_prod_map_of_aemeasurable _ _ hz hs] at h
  have h' := congrArg (fun μ : Measure (α × (TimeSamples → ℝ)) => μ.map F) h
  have hm : AEMeasurable (Prod.map Z (pathSamples B)) (P.prod P) := hz.comp_fst.prodMk hs.comp_snd
  rw [hf.aemeasurable.map_map_of_aemeasurable (hz.prodMk hs),
    hf.aemeasurable.map_map_of_aemeasurable hm] at h'
  refine (Measure.map_congr ?_).trans (h'.trans (Measure.map_congr ?_))
  · filter_upwards [hb.cont] with ω hω
    exact (he ω hω _).symm
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb.cont] with q hq
    exact he _ hq _

theorem changed_law (hb : IsBrownianReal B P) (hx : AEMeasurable X P)
    (hi : IndepFun X (fun ω t => B t ω) P) (θ σ : ℝ) :
    P.map (changed B θ σ X) = (P.prod P).map (productChange B θ σ X) := by
  refine clock_transfer hb hx hi (fun z => θ*z.1 + σ*pathAt z)
    (measurable_fst.const_mul _ |>.add (pathAt_measurable.const_mul _))
    (timeChange B θ σ) ?_
  intro ω hω x
  simp only [timeChange,pathAt_eval hω]

theorem changed_pair_law (hb : IsBrownianReal B P) (hx : AEMeasurable X P)
    (hy : AEMeasurable Y P)
    (hi : IndepFun (fun ω => (X ω,Y ω)) (fun ω t => B t ω) P) (θ σ : ℝ) :
    P.map (fun ω => (changed B θ σ X ω,changed B θ σ Y ω)) =
      (P.prod P).map (fun q => (productChange B θ σ X q,productChange B θ σ Y q)) := by
  refine clock_transfer hb (hx.prodMk hy) hi
    (fun z => (θ*z.1.1 + σ*pathAt (z.1.1,z.2), θ*z.1.2 + σ*pathAt (z.1.2,z.2))) ?_
    (fun x ω => (timeChange B θ σ x.1 ω,timeChange B θ σ x.2 ω)) ?_
  · have := pathAt_measurable
    fun_prop
  intro ω hω x
  simp only [timeChange,pathAt_eval hω]

omit [IsProbabilityMeasure P] in
theorem covariance_of_pair_law {U V : Ω' → ℝ} (hx : AEMeasurable X P) (hy : AEMeasurable Y P)
    (hu : AEMeasurable U Q) (hv : AEMeasurable V Q)
    (h : P.map (fun ω => (X ω,Y ω)) = Q.map (fun q => (U q,V q))) :
    covariance X Y P = covariance U V Q := by
  let μ := Q.map (fun q => (U q,V q))
  have hl : HasLaw (fun ω => (X ω,Y ω)) μ P := ⟨hx.prodMk hy,h⟩
  have hr : HasLaw (fun q => (U q,V q)) μ Q := ⟨hu.prodMk hv,rfl⟩
  exact (hl.covariance_fun_comp measurable_fst.aemeasurable measurable_snd.aemeasurable).trans
    (hr.covariance_fun_comp measurable_fst.aemeasurable measurable_snd.aemeasurable).symm

end BJ2026
