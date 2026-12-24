module

public import BJ2026.Resolution
public import BJ2026.MarkedMultiple

/-!
# Scalar and field chaos expansions on the noise space

The following subspaces are defined as closed spans. The ambient
probability space may also carry randomness independent of the noise.
Reconstruction and duality concern the Poisson subspaces.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {n : ℕ}

def scalarSystem (ξ : Noise d P) :
    Resolution (fun n => Tensor ξ.intensity n) (Lp ℝ 2 P) (TimeBox ξ) where
  u _ := TimeBox.kernel
  v _ := TimeBox.value
  gram := multipleGram ξ
  orth h i j := i.value_orthogonal j h

def fieldSystem (ξ : Noise d P) :
    Resolution (fun n => Tensor ξ.intensity (n+1)) (Lp ℝ 2 (P.prod ξ.intensity))
      (FieldBox ξ) where
  u _ := FieldBox.kernel
  v _ := FieldBox.value
  gram := markedGram ξ
  orth h i j := i.orthogonal j h

abbrev scalarSpace (ξ : Noise d P) := (scalarSystem ξ).total
abbrev fieldSpace (ξ : Noise d P) := (fieldSystem ξ).total

abbrev coefficient (ξ : Noise d P) (n : ℕ) := (scalarSystem ξ).coeff n
abbrev fieldCoefficient (ξ : Noise d P) (n : ℕ) := (fieldSystem ξ).coeff n

def scalarKernels (ξ : Noise d P) (Y : Lp ℝ 2 P) : Chaos ξ.intensity :=
  fun n => coefficient ξ n Y
def fieldKernels (ξ : Noise d P) (V : Lp ℝ 2 (P.prod ξ.intensity)) :
    MarkedChaos ξ.intensity := fun n => fieldCoefficient ξ n V

theorem symmetric_of_mem {q : Tensor ξ.intensity n}
    (hq : q ∈ closedSpan ((scalarSystem ξ).u n)) : Symmetric q := by
  intro σ
  apply closedSpan_induction (p := fun z => permute σ z = z) _ _ _ _ _ hq
  · intro i; exact symmetric_sym i.ordered σ
  · simp
  · intro a b ha hb; rw [map_add,ha,hb]
  · intro r a ha; rw [map_smul,ha]
  · exact isClosed_eq (permute σ).continuous continuous_id

theorem past_of_mem {q : Tensor ξ.intensity (n+1)}
    (hq : q ∈ closedSpan ((fieldSystem ξ).u n)) : PastSymmetric q := by
  intro σ he
  apply closedSpan_induction (p := fun z => permute σ z = z) _ _ _ _ _ hq
  · intro i; exact past_partialSym i.ordered σ he
  · simp
  · intro a b ha hb; rw [map_add,ha,hb]
  · intro r a ha; rw [map_smul,ha]
  · exact isClosed_eq (permute σ).continuous continuous_id

theorem inChaos_coeff (ξ : Noise d P) (Y : Lp ℝ 2 P) :
    InChaos (scalarKernels ξ Y) :=
  ⟨fun n => symmetric_of_mem ((scalarSystem ξ).coeff_mem n Y),(scalarSystem ξ).bessel Y⟩

theorem inMarked_coeff (ξ : Noise d P) (V : Lp ℝ 2 (P.prod ξ.intensity)) :
    InMarkedChaos (fieldKernels ξ V) :=
  ⟨fun n => past_of_mem ((fieldSystem ξ).coeff_mem n V),(fieldSystem ξ).bessel V⟩

def expand (ξ : Noise d P) (f : Chaos ξ.intensity) := ∑' n, multiple ξ n (f n)
def expandField (ξ : Noise d P) (h : MarkedChaos ξ.intensity) :=
  ∑' n, markedMultiple ξ n (h n)

variable {f : Chaos ξ.intensity} {h : MarkedChaos ξ.intensity}
    {Y X : Lp ℝ 2 P} {V U : Lp ℝ 2 (P.prod ξ.intensity)}

theorem expand_converges (hf : InChaos f) :
    HasSum (fun n => multiple ξ n (f n)) (expand ξ f) :=
  ((scalarSystem ξ).series (f := f) (fun n => symmetric_dense (hf.symmetric n)) hf.summable).hasSum

theorem expandField_converges (hh : InMarkedChaos h) :
    HasSum (fun n => markedMultiple ξ n (h n)) (expandField ξ h) :=
  ((fieldSystem ξ).series (f := h) (fun n => past_dense (hh.symmetric n)) hh.summable).hasSum

theorem expand_mem (hf : InChaos f) : expand ξ f ∈ scalarSpace ξ :=
  (scalarSystem ξ).total_of_series (f := f) (expand_converges hf)

theorem expandField_mem (hh : InMarkedChaos h) : expandField ξ h ∈ fieldSpace ξ :=
  (fieldSystem ξ).total_of_series (f := h) (expandField_converges hh)

theorem kernels_expand (hf : InChaos f) : scalarKernels ξ (expand ξ f) = f :=
  funext ((scalarSystem ξ).recover (f := f) (fun n => symmetric_dense (hf.symmetric n))
    (expand_converges hf))

theorem kernels_expandField (hh : InMarkedChaos h) : fieldKernels ξ (expandField ξ h) = h :=
  funext ((fieldSystem ξ).recover (f := h) (fun n => past_dense (hh.symmetric n))
    (expandField_converges hh))

theorem poisson_expansion (hy : Y ∈ scalarSpace ξ) :
    HasSum (fun n => multiple ξ n (scalarKernels ξ Y n)) Y := (scalarSystem ξ).expansion hy

theorem poisson_field_expansion (hv : V ∈ fieldSpace ξ) :
    HasSum (fun n => markedMultiple ξ n (fieldKernels ξ V n)) V := (fieldSystem ξ).expansion hv

theorem poisson_pair (hx : X ∈ scalarSpace ξ) :
    ⟪X,Y⟫ = chaosPair (scalarKernels ξ X) (scalarKernels ξ Y) :=
  (scalarSystem ξ).pairing hx

theorem poisson_field_pair (hu : U ∈ fieldSpace ξ) :
    ⟪U,V⟫ = markedPair (fieldKernels ξ U) (fieldKernels ξ V) :=
  (fieldSystem ξ).pairing hu

theorem poisson_parseval (hy : Y ∈ scalarSpace ξ) :
    ‖Y‖ ^ 2 = ∑' n, chaosSq (scalarKernels ξ Y) n :=
  (scalarSystem ξ).parseval hy

theorem poisson_field_parseval (hv : V ∈ fieldSpace ξ) :
    ‖V‖ ^ 2 = ∑' n, markedSq (fieldKernels ξ V) n :=
  (fieldSystem ξ).parseval hv

end BJ2026
