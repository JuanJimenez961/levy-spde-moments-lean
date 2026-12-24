module

public import BJ2026.RealInversion

/-!
# Real spectral data, joint inversion and existence in Definition 3
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable {x : Space d} {h : Space d → ℂ} {l : ℝ}

variable {D₀ : ST d → ℝ} {g : ℝ → Space d → ℂ} {z : ST d} {v : Space d}

open FourierTransform SchwartzMap
open scoped ComplexConjugate

theorem SpectralPair.hermitian (A : SpectralPair κ h) :
    ∀ᵐ u ∂volume, h (-u) = conj (h u) := by
  have hn : tempered (fun u => h (-u)) := by
    obtain ⟨hm,l,hl,hi⟩ := A.symbol
    refine ⟨hm.comp measurable_neg,l,hl,?_⟩
    simpa only [Function.comp_def,norm_neg] using
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have hc : tempered (fun u => conj (h u)) := by
    obtain ⟨hm,l,hl,hi⟩ := A.symbol
    exact ⟨Complex.continuous_conj.measurable.comp hm,l,hl,by simpa using hi⟩
  refine schwartz_unique hn.local hc.local ?_
  suffices e : ∀ φ : 𝓢(Space d,ℂ), (∫ u, 𝓕 φ u * h (-u)) = ∫ u, 𝓕 φ u * conj (h u)
    from fun φ => by simpa only [fourier_fourierInv_eq] using e (𝓕⁻ φ)
  intro φ
  have e := congrArg (conj : ℂ → ℂ) (A.eq.pair φ)
  simp only [← integral_conj,map_mul,starRingEnd_self_apply,Complex.conj_ofReal] at e
  rw [← e,A.eq.inverse,← integral_neg_eq_self]
  simp only [neg_neg,fourier_coe,fourierInv_coe,Real.fourierInv_eq_fourier_neg]

theorem ae_dt_of_during {Q : ℝ → Prop} (h : ∀ T, 0 < T → ∀ᵐ t ∂during T, Q t) :
    ∀ᵐ t ∂dt, Q t := by
  have he (n : ℕ) : ∀ᵐ t ∂dt, t ∈ Ioo 0 (↑n+1 : ℝ) → Q t := by
    rw [← ae_restrict_iff' measurableSet_Ioo,during_restrict]
    exact h _ (by positivity)
  filter_upwards [ae_all_iff.mpr he,show ∀ᵐ t ∂dt, 0 < t from
    ae_restrict_mem measurableSet_Ioi] with t ht hp
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨hp,by linarith⟩

structure LinearSymbol (g : ℝ → Space d → ℂ) (h : Space d → ℂ) : Prop where
  meas : Measurable (Function.uncurry g)
  color : Measurable h
  hermitian : ∀ᵐ t ∂dt, ∀ᵐ u ∂volume, g t (-u) * h (-u) = conj (g t u * h u)
  linear : ∀ T, 0 < T → (∫⁻ t, ∫⁻ u, ‖g t u‖ₑ ^ (2:ℝ) * ‖h u‖ₑ ^ (2:ℝ) ∂volume
    ∂during T) ≠ ∞

theorem LinearSymbol.mem (b : LinearSymbol g h) :
    ∀ᵐ t ∂dt, MemLp (fun u => g t u * h u) 2 volume := by
  have hm : Measurable (Function.uncurry (fun t u => g t u * h u)) :=
    b.meas.mul (b.color.comp measurable_snd)
  apply ae_dt_of_during
  intro T ht
  have hf : (∫⁻ t, power2 volume (fun u => g t u * h u) ∂during T) ≠ ∞ := by
    simpa only [power2,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le] using
      b.linear T ht
  filter_upwards [ae_lt_top (power2_meas hm) hf] with t hh
  exact (energy_iff (hm.comp measurable_prodMk_left)).mp hh.ne

theorem LinearSymbol.column (b : LinearSymbol g h) : ∃ D, FourierColumn g h D := by
  obtain ⟨D,hd,he⟩ := inverse_family (F := fun t u => g t u * h u)
    (b.meas.mul (b.color.comp measurable_snd))
  refine ⟨D,hd,?_,b.linear⟩
  filter_upwards [b.mem,b.hermitian] with t ht hh using he t ht hh

theorem linear_solution (hw : ξ.White) (b : LinearSymbol g h) :
    ∃ D V, FourierColumn g h D ∧ ξ.Predictable V ∧ LinearSolution ξ D V ∧
      MeanContinuous P V ∧ ∀ v, Equivariant ξ v V := by
  obtain ⟨D,hD⟩ := b.column
  obtain ⟨V,hv⟩ := linear_predictable hw hD.local
  exact ⟨D,V,hD,hv⟩

end BJ2026
