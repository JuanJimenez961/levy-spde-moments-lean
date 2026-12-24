module

public import BJ2026.GammaBasis
public import LevyIntegration.Law.Independence

/-!
# Gamma increments on disjoint sets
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

variable [IsProbabilityMeasure P]

theorem gammaValue_law (ha : 0 < a) (hb : 0 < b) (hw : ξ.White)
    (hν : ξ.ν = gammaMarks a b) (hy : ξ.BasisValue (Prod.fst ⁻¹' D) Y)
    (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    P.map (fun ω => Y ω + a * (base d).real D / b) = gammaValue a b ((base d).real D) := by
  let c := a * (base d).real D / b
  have hs := ξ.simpleField_set hm hf
  have hY := ((basis_iff_integral hs).mp hy).aemeasurable hs.1
  have hc : Measurable (fun x => x + c) := measurable_id.add_const c
  calc
    _ = (P.map Y).map (fun x => x + c) := (hc.aemeasurable.map_map_of_aemeasurable hY).symm
    _ = _ := by
      rw [gamma_centered_law ha hb hw hν hy hm hf,Measure.map_map hc (by fun_prop)]
      simp [Function.comp_def,c]

omit [IsProbabilityMeasure P] in
theorem gamma_independent {ι : Type*} {E : ι → Set (ST d)} {Z : ι → Ω → ℝ}
    (a b : ℝ) (hz : ∀ i, ξ.BasisValue (Prod.fst ⁻¹' E i) (Z i))
    (hm : ∀ i, MeasurableSet (E i)) (hf : ∀ i, base d (E i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint E)) :
    iIndepFun (fun i ω => Z i ω + a * (base d).real (E i) / b) P :=
  (BasisValue.iIndepFun hz hm hf hd).comp (γ := fun _ => ℝ)
    (fun i x => x + a * (base d).real (E i) / b) (fun _ => by fun_prop)

end BJ2026
