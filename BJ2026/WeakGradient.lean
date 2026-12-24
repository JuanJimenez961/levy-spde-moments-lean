module

public import BJ2026.PartialSymbol

/-!
# Equivalence with weak first derivatives in L² and equality of the two Dirichlet integrals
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

structure RealH1 (k : Space d → ℝ) (D : Fin d → Space d → ℝ) : Prop where
  meas : Measurable k
  square : MemLp k 2 volume
  coord : ∀ i, Measurable (D i)
  grad : ∀ i, MemLp (D i) 2 volume
  weak : ∀ i, WeakPartial k i (D i)

theorem complexify_lp : MemLp (complexify k) 2 volume ↔ MemLp k 2 volume :=
  ⟨fun hk => hk.re, fun hk => hk.ofReal (K := ℂ)⟩

theorem WeakTransform.real_symm (H : WeakTransform (complexify k) ψ)
    (hp : MemLp ψ 2 volume) :
    ∀ᵐ x ∂volume, ψ (-x) = conj (ψ x) := by
  have hn : MemLp (fun x => ψ (-x)) 2 volume :=
    hp.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hc : MemLp (fun x => conj (ψ x)) 2 volume :=
    hp.mono (Complex.continuous_conj.comp_aestronglyMeasurable hp.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp)
  refine schwartz_unique (hn.locallyIntegrable (by norm_num)) (hc.locallyIntegrable (by norm_num)) ?_
  suffices e : ∀ u : 𝓢(Space d,ℂ), (∫ x, 𝓕 u x * ψ (-x)) = ∫ x, 𝓕 u x * conj (ψ x)
    from fun u => by simpa only [fourier_fourierInv_eq] using e (𝓕⁻ u)
  intro u
  have e := congrArg (conj : ℂ → ℂ) (H.pair u)
  have h₀ (x) : conj (complexify k x) = complexify k x := Complex.conj_ofReal _
  simp only [← integral_conj,map_mul,starRingEnd_self_apply,h₀] at e
  rw [← e,H.inverse,← integral_neg_eq_self]
  simp only [neg_neg,fourier_coe,fourierInv_coe,Real.fourierInv_eq_fourier_neg]

theorem SobolevTest.partial_exists (T : SobolevTest k ψ) (i : Fin d) :
    ∃ f, Measurable f ∧ MemLp f 2 volume ∧ WeakPartial k i f := by
  have hp := T.kinetic_finite
  rw [kinetic_sum T.freq,ENNReal.sum_ne_top] at hp
  have hi := (energy_iff (partialSymbol_meas i T.freq)).mp (hp i (Finset.mem_univ i))
  have hs : ∀ᵐ x ∂volume, partialSymbol i ψ (-x) = conj (partialSymbol i ψ x) := by
    filter_upwards [T.transform.real_symm (T.transform.memLp.mp T.physLp)] with x hx
    simp [partialSymbol,hx,map_ofNat]
  let u := (𝓕⁻ (hi.toLp _) : L2Space d)
  have ht : WeakTransform u (partialSymbol i ψ) := by
    have h' := WeakTransform.fromLp (𝓕⁻ (hi.toLp _))
    rw [fourier_fourierInv_eq] at h'
    exact h'.congr EventuallyEq.rfl hi.coeFn_toLp
  have he := ht.real_of_hermitian (Lp.memLp u) hs
  have hm : MemLp (fun x => (u x).re) 2 volume := (Lp.memLp u).re
  refine ⟨fun x => (u x).re,Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable u).measurable,
    hm,(T.transform.partial_iff (complexify_lp.mpr hm) i).mpr ?_⟩
  exact ht.congr (he.mono fun _ hx => hx.symm) EventuallyEq.rfl

theorem SobolevTest.realH1 (T : SobolevTest k ψ) : ∃ D, RealH1 k D := by
  choose D hm hi hw using T.partial_exists
  exact ⟨D,T.physical,complexify_lp.mp T.physLp,hm,hi,hw⟩

theorem RealH1.sobolev (T : RealH1 k D) : ∃ ψ, SobolevTest k ψ := by
  let u := (complexify_lp.mpr T.square).toLp _
  let v := (𝓕 u : L2Space d)
  have ht : WeakTransform (complexify k) v :=
    (WeakTransform.fromLp u).congr (complexify_lp.mpr T.square).coeFn_toLp EventuallyEq.rfl
  have hm := (Lp.stronglyMeasurable v).measurable
  refine ⟨v,T.meas,hm,ht,?_⟩
  rw [sobolevEnergy_split hm,kinetic_sum hm,ENNReal.add_ne_top,ENNReal.sum_ne_top]
  refine ⟨(energy_iff hm).mpr (Lp.memLp v),fun i _ => ?_⟩
  have hD := complexify_lp.mpr (T.grad i)
  rw [← ((ht.partial_iff hD i).mp (T.weak i)).energy]
  exact (power2_finite hD.aestronglyMeasurable).mpr hD

theorem realH1_iff : (∃ D, RealH1 k D) ↔ ∃ ψ, SobolevTest k ψ :=
  ⟨fun ⟨_,T⟩ => T.sobolev,fun ⟨_,T⟩ => T.realH1⟩

end BJ2026
