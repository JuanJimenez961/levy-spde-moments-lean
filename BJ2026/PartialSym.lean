module

public import BJ2026.Multiple

/-!
# Symmetrizing only the random arguments of a field kernel

The subgroup fixing the last coordinate is identified with permutations
of the other n coordinates. Its average is the orthogonal projection
onto the space of field kernels.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open Equiv
variable {n : ℕ}

def withLast (σ : Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
  Fin.snoc (α := fun _ => Fin (n+1)) (fun i => (σ i).castSucc) (Fin.last n)

theorem withLast_inv (σ : Perm (Fin n)) : Function.LeftInverse (withLast σ⁻¹) (withLast σ) := by
  intro i
  cases i using Fin.lastCases <;> simp [withLast]

def fixLast (σ : Perm (Fin n)) : Perm (Fin (n+1)) where
  toFun := withLast σ
  invFun := withLast σ⁻¹
  left_inv := withLast_inv σ
  right_inv := by simpa [Function.RightInverse] using withLast_inv σ⁻¹

@[simp] theorem fixLast_last (σ : Perm (Fin n)) : fixLast σ (Fin.last n) = Fin.last n :=
  by simp [fixLast,withLast]

@[simp] theorem fixLast_castSucc (σ : Perm (Fin n)) (i : Fin n) :
    fixLast σ i.castSucc = (σ i).castSucc := by simp [fixLast,withLast]

theorem fixLast_mul (σ τ : Perm (Fin n)) : fixLast (σ * τ) = fixLast σ * fixLast τ := by
  ext i
  cases i using Fin.lastCases <;> simp

@[simp] theorem fixLast_one : fixLast (1 : Perm (Fin n)) = 1 := by
  ext i
  cases i using Fin.lastCases <;> simp

theorem exists_fixLast {τ : Perm (Fin (n+1))} (h : τ (Fin.last n) = Fin.last n) :
    ∃ σ : Perm (Fin n), fixLast σ = τ := by
  have H (i : Fin n) : ∃ k : Fin n, k.castSucc = τ i.castSucc := by
    have e : τ i.castSucc ≠ Fin.last n :=
      fun he => i.castSucc_ne_last (τ.injective (he.trans h.symm))
    simpa using Fin.exists_succAbove_eq e
  choose s hs using H
  have hi : Function.Injective s :=
    fun i j he => Fin.castSucc_injective n (τ.injective
      ((hs i).symm.trans ((congrArg Fin.castSucc he).trans (hs j))))
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hi),?_⟩
  apply Equiv.ext
  intro i
  cases i using Fin.lastCases with
  | last => rw [fixLast_last,h]
  | cast i => rw [fixLast_castSucc]; exact hs i

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]
    {f g : Tensor μ (n+1)}

def partialSym (h : Tensor μ (n+1)) :=
  (factorialWeight n)⁻¹ • ∑ σ : Perm (Fin n), permute (fixLast σ) h

theorem past_partialSym (h : Tensor μ (n+1)) : PastSymmetric (partialSym h) := by
  intro τ he
  obtain ⟨σ,rfl⟩ := exists_fixLast he
  rw [partialSym,map_smul,map_sum]
  simp_rw [← permute_mul,← fixLast_mul]
  exact congrArg ((factorialWeight n)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft σ) fun π => permute (fixLast π) h)

theorem sym_partialSym (h : Tensor μ (n+1)) : sym (partialSym h) = sym h := by
  rw [partialSym,sym_smul,sym_sum]
  simp_rw [sym_permute]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (factorialWeight_pos n).ne' _

theorem inner_partialSym (hf : PastSymmetric f) (g : Tensor μ (n+1)) :
    ⟪f,partialSym g⟫ = ⟪f,g⟫ := by
  have H (σ : Perm (Fin n)) : ⟪f,permute (fixLast σ) g⟫ = ⟪f,g⟫ := by
    simpa only [hf _ (fixLast_last σ)] using (permute (fixLast σ)).inner_map_map f g
  rw [partialSym,real_inner_smul_right,inner_sum]
  simp_rw [H]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (factorialWeight_pos n).ne' _

def PrefixOrdered (time : Z → ℝ) (f : Tensor μ (n+1)) :=
  ∀ᵐ x ∂tensorMeasure μ (n+1), f x ≠ 0 → StrictMono (time ∘ (x ∘ Fin.castSucc))

theorem prefix_inner {time : Z → ℝ} (hf : PrefixOrdered time f) (hg : PrefixOrdered time g) :
    factorialWeight n * ⟪partialSym f,partialSym g⟫ = ⟪f,g⟫ := by
  rw [real_inner_comm,inner_partialSym (past_partialSym g),real_inner_comm,partialSym,
    real_inner_smul_right,inner_sum,Finset.sum_eq_single (1 : Perm (Fin n))]
  · rw [fixLast_one,permute_one,mul_inv_cancel_left₀ (factorialWeight_pos n).ne']
  · intro σ _ he
    apply inner_permute_zero
    filter_upwards [hf,(tensor_reindex μ (fixLast σ)).quasiMeasurePreserving.ae hg]
      with x hx hy
    intro h₁ h₂
    apply he
    apply ordered_perm_unique (hx h₁)
    have e : x ∘ Fin.castSucc ∘ σ = (x ∘ fixLast σ) ∘ Fin.castSucc := by
      funext i; simp
    rw [Function.comp_assoc x Fin.castSucc σ,e]
    exact hy h₂
  · simp

end BJ2026
