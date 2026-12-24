module

public import LevyIntegration.Noise
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Multiple integrals and symmetrization in Section 7

A kernel of order n is an actual L² equivalence class on the n-fold
product of the marked intensity space. In particular the convention
for order zero is L² of the empty product, a one-dimensional space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open Equiv

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ] {n : ℕ}

abbrev tensorMeasure (μ : Measure Z) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)
abbrev Tensor (μ : Measure Z) (n : ℕ) := Lp ℝ 2 (tensorMeasure μ n)

def factorialWeight (n : ℕ) : ℝ := (n.factorial : ℝ)

theorem factorialWeight_pos (n : ℕ) : 0 < factorialWeight n :=
  Nat.cast_pos.mpr (Nat.factorial_pos n)

theorem factorialWeight_succ (n : ℕ) :
    factorialWeight (n+1) = (n+1:ℝ) * factorialWeight n := by
  simp [factorialWeight, Nat.factorial_succ]

theorem tensor_reindex (μ : Measure Z) [SigmaFinite μ] (σ : Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → Z => x ∘ σ) (tensorMeasure μ n) (tensorMeasure μ n) := by
  have e : (fun x : Fin n → Z => x ∘ σ) =
      (MeasurableEquiv.piCongrLeft (fun _ => Z) σ.symm : (Fin n → Z) → Fin n → Z) := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact (Equiv.piCongrLeft_apply_apply (fun _ => Z) σ.symm x (σ i)).symm.trans (by simp)
  rw [e]
  exact measurePreserving_piCongrLeft (fun _ => μ) σ.symm

def permute (σ : Perm (Fin n)) : Tensor μ n →ₗᵢ[ℝ] Tensor μ n :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (tensor_reindex μ σ)

theorem permute_ae (σ : Perm (Fin n)) (f : Tensor μ n) :
    ⇑(permute σ f) =ᵐ[tensorMeasure μ n] (fun x => f (x ∘ σ)) :=
  Lp.coeFn_compMeasurePreserving f (tensor_reindex μ σ)

@[simp] theorem permute_one (f : Tensor μ n) : permute 1 f = f :=
  Lp.compMeasurePreserving_id_apply f

theorem permute_mul (σ τ : Perm (Fin n)) (f : Tensor μ n) :
    permute (σ * τ) f = permute σ (permute τ f) :=
  Lp.compMeasurePreserving_comp_apply f (tensor_reindex μ τ) (tensor_reindex μ σ)

def Symmetric (f : Tensor μ n) := ∀ σ, permute σ f = f

def PastSymmetric (h : Tensor μ (n+1)) :=
  ∀ σ : Perm (Fin (n+1)), σ (Fin.last n) = Fin.last n → permute σ h = h

/-- Average over all permutations, with the identity included. -/
def sym (f : Tensor μ n) : Tensor μ n :=
  (factorialWeight n)⁻¹ • ∑ σ : Perm (Fin n), permute σ f

theorem symmetric_sym (f : Tensor μ n) : Symmetric (sym f) := by
  intro τ
  rw [sym,map_smul,map_sum]
  simp_rw [← permute_mul]
  exact congrArg ((factorialWeight n)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft τ) fun σ => permute σ f)

theorem sym_permute (τ : Perm (Fin n)) (f : Tensor μ n) : sym (permute τ f) = sym f := by
  unfold sym
  simp_rw [← permute_mul]
  exact congrArg ((factorialWeight n)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulRight τ) fun σ => permute σ f)

theorem sym_of_symmetric {f : Tensor μ n} (hf : Symmetric f) : sym f = f := by
  unfold sym
  simp_rw [hf _]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (factorialWeight_pos n).ne' f

theorem inner_sym {f : Tensor μ n} (hf : Symmetric f) (g : Tensor μ n) :
    ⟪f, sym g⟫ = ⟪f, g⟫ := by
  have hi (σ : Perm (Fin n)) : ⟪f, permute σ g⟫ = ⟪f, g⟫ := by
    simpa only [hf σ] using (permute σ).inner_map_map f g
  rw [sym,real_inner_smul_right, inner_sum]
  simp_rw [hi]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (factorialWeight_pos n).ne' _

theorem inner_sym_sym (f g : Tensor μ n) :
    ⟪sym f, sym g⟫ = ⟪f, sym g⟫ := by
  rw [real_inner_comm,inner_sym (symmetric_sym g),real_inner_comm]

theorem sym_smul (r : ℝ) (f : Tensor μ n) : sym (r • f) = r • sym f := by
  unfold sym
  simp_rw [map_smul]
  rw [← Finset.smul_sum, smul_comm]

theorem sym_sum {ι : Type*} (s : Finset ι) (f : ι → Tensor μ n) :
    sym (∑ i ∈ s, f i) = ∑ i ∈ s, sym (f i) := by
  unfold sym
  simp_rw [map_sum]
  rw [Finset.sum_comm,Finset.smul_sum]

theorem PastSymmetric.permute_eq {h : Tensor μ (n+1)} (hh : PastSymmetric h)
    {σ τ : Perm (Fin (n+1))} (he : σ (Fin.last n) = τ (Fin.last n)) :
    permute σ h = permute τ h := by
  have e := hh (τ⁻¹ * σ) (by simp [Perm.mul_apply,he])
  calc
    permute σ h = permute (τ * (τ⁻¹ * σ)) h := by simp
    _ = _ := by rw [permute_mul,e]

/-- The n+1 possible positions of the marked argument. -/
def lastAverage (h : Tensor μ (n+1)) :=
  (n+1:ℝ)⁻¹ • ∑ i : Fin (n+1), permute (swap (Fin.last n) i) h

theorem symmetric_lastAverage {h : Tensor μ (n+1)} (hh : PastSymmetric h) :
    Symmetric (lastAverage h) := by
  intro σ
  rw [lastAverage,map_smul,map_sum]
  congr 1
  rw [← Equiv.sum_comp σ (fun i => permute (swap (Fin.last n) i) h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← permute_mul]
  apply hh.permute_eq
  simp

/-- The symmetrization in Lemma 7.1 with the original last argument also included, even for n = 0. -/
theorem sym_last {h : Tensor μ (n+1)} (hh : PastSymmetric h) :
    sym h = lastAverage h := by
  refine Eq.trans ?_ (sym_of_symmetric (symmetric_lastAverage hh))
  rw [lastAverage,sym_smul,sym_sum]
  simp_rw [sym_permute]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_add,Nat.cast_one,inv_smul_smul₀ (by positivity : (n+1:ℝ) ≠ 0)]

end BJ2026
