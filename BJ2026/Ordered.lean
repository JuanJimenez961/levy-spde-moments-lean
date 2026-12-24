module

public import BJ2026.Divergence

/-!
# Time supports of predictable and ordered Poisson kernels

The last variable of a predictable kernel is later than every one of
the random arguments. For an ordered kernel all times are increasing.
The identities use disjoint support, without a change on time diagonals.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open Equiv
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SigmaFinite μ]
    {n : ℕ} {time : Z → ℝ}

def LastSupport (time : Z → ℝ) (h : Tensor μ (n+1)) :=
  ∀ᵐ x ∂tensorMeasure μ (n+1), h x ≠ 0 →
    ∀ i, i ≠ Fin.last n → time (x i) < time (x (Fin.last n))

def OrderedSupport (time : Z → ℝ) (f : Tensor μ n) :=
  ∀ᵐ x ∂tensorMeasure μ n, f x ≠ 0 → StrictMono (time ∘ x)

theorem inner_permute_zero {f g : Tensor μ n} (σ : Perm (Fin n))
    (hd : ∀ᵐ x ∂tensorMeasure μ n, f x ≠ 0 → g (x ∘ σ) ≠ 0 → False) :
    ⟪f, permute σ g⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hd,permute_ae σ g] with x hx he
  by_cases e : f x = 0
  · simp [e]
  · have h : g (x ∘ σ) = 0 := by_contra (hx e)
    simp [he,h]

theorem LastSupport.swap_orthogonal {f g : Tensor μ (n+1)} (hf : LastSupport time f)
    (hg : LastSupport time g) {i : Fin (n+1)} (hi : i ≠ Fin.last n) :
    ⟪f, permute (swap (Fin.last n) i) g⟫ = 0 := by
  apply inner_permute_zero
  filter_upwards [hf,(tensor_reindex μ (swap (Fin.last n) i)).quasiMeasurePreserving.ae hg]
    with x h₁ h₂
  intro e₁ e₂
  apply (h₁ e₁ i hi).not_ge
  exact le_of_lt (by simpa using h₂ e₂ i hi)

theorem inner_sym_last {f g : Tensor μ (n+1)} (hf : LastSupport time f)
    (hg : LastSupport time g) (hs : PastSymmetric g) :
    ⟪sym f,sym g⟫ = (n+1:ℝ)⁻¹ * ⟪f,g⟫ := by
  rw [inner_sym_sym,sym_last hs,lastAverage,real_inner_smul_right,inner_sum,
    Finset.sum_eq_single (Fin.last n)]
  · rw [swap_self]
    change _ * ⟪f,permute 1 g⟫ = _
    rw [permute_one]
  · exact fun _ _ hi => hf.swap_orthogonal hg hi
  · simp

theorem predictable_norm {h : Tensor μ (n+1)} (ht : LastSupport time h)
    (hs : PastSymmetric h) :
    factorialWeight (n+1) * ‖sym h‖^2 = factorialWeight n * ‖h‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_sym_last ht ht hs,
    factorialWeight_succ]
  field_simp

/-- The adjoint on kernels with predictable time support is an isometry. -/
theorem divergencePredictable {h : MarkedChaos μ} (hh : InMarkedChaos h)
    (ht : ∀ n, LastSupport time (h n)) :
    IsDivergence h (creation h) ∧
      (∑' n, chaosSq (creation h) n) = ∑' n, markedSq h n := by
  have e : creationSq h = markedSq h :=
    funext fun n => predictable_norm (ht n) (hh.symmetric n)
  have hd := creation_divergence hh (e.symm ▸ hh.summable : Summable (creationSq h))
  exact ⟨hd,by rw [hd.norm,e]⟩

omit [MeasurableSpace Z] in
theorem ordered_perm_unique {x : Fin n → Z} {σ : Perm (Fin n)}
    (hx : StrictMono (time ∘ x)) (hy : StrictMono (time ∘ (x ∘ σ))) : σ = 1 := by
  have hσ : StrictMono σ := fun _ _ hij => hx.lt_iff_lt.mp (hy hij)
  have hτ : StrictMono σ.symm := by
    intro i j hij
    exact hσ.lt_iff_lt.mp (by simpa)
  ext i
  exact le_antisymm (by simpa using hτ.id_le (σ i)) (hσ.id_le i)

theorem OrderedSupport.orthogonal {f g : Tensor μ n} (hf : OrderedSupport time f)
    (hg : OrderedSupport time g) {σ : Perm (Fin n)} (he : σ ≠ 1) :
    ⟪f,permute σ g⟫ = 0 := by
  apply inner_permute_zero
  filter_upwards [hf,(tensor_reindex μ σ).quasiMeasurePreserving.ae hg] with x h₁ h₂
  exact fun e₁ e₂ => he (ordered_perm_unique (h₁ e₁) (h₂ e₂))

/-- Corollary 7.4. Factorial cancellation for a kernel on the open simplex. -/
theorem ordered_factorial {f : Tensor μ n} (hf : OrderedSupport time f) :
    factorialWeight n * ‖sym f‖^2 = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_sym_sym,sym,real_inner_smul_right,inner_sum,
    Finset.sum_eq_single (1 : Perm (Fin n))]
  · rw [permute_one,real_inner_self_eq_norm_sq,mul_inv_cancel_left₀ (factorialWeight_pos n).ne']
  · exact fun _ _ he => hf.orthogonal hf he
  · simp

end BJ2026
