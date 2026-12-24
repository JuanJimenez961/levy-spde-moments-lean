module

public import BJ2026.ConfigKernel
public import Mathlib.Probability.IdentDistrib

/-!
# Simultaneous translation of functions of the Poisson measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {e : Equation} {a : ST d} {v : Space d} {I J : Ω → ℝ}


/-- The same measurable functional, evaluated on N and on N^(v).
The representatives may be chosen separately at each deterministic point. -/
def ShiftPair (ξ : Noise d P) (v : Space d) (I J : Ω → ℝ) :=
  ∃ F : Config d → ℝ, Measurable F ∧ I =ᵐ[P] F ∘ ξ.N ∧ J =ᵐ[P] F ∘ (translated ξ v).N

def Equivariant (ξ : Noise d P) (v : Space d) (Z : LevyIntegration.Field d Ω) :=
  ∀ a : ST d, ShiftPair ξ v (pt Z a) (pt Z (move v a))

namespace ShiftPair
variable {I' J' : Ω → ℝ} {X Y : ℕ → Ω → ℝ}

theorem constant (ξ : Noise d P) (v : Space d) (r : ℝ) :
    ShiftPair ξ v (fun _ => r) (fun _ => r) :=
  ⟨fun _ => r,measurable_const,EventuallyEq.rfl,EventuallyEq.rfl⟩

theorem congr (h : ShiftPair ξ v I J) (hi : I' =ᵐ[P] I) (hj : J' =ᵐ[P] J) :
    ShiftPair ξ v I' J' := by
  obtain ⟨F,hm,h1,h2⟩ := h
  exact ⟨F,hm,hi.trans h1,hj.trans h2⟩

theorem comp (h : ShiftPair ξ v I J) {f : ℝ → ℝ} (hf : Measurable f) :
    ShiftPair ξ v (f ∘ I) (f ∘ J) := by
  obtain ⟨F,hm,h1,h2⟩ := h
  exact ⟨f ∘ F,hf.comp hm,h1.fun_comp f,h2.fun_comp f⟩

theorem add (h : ShiftPair ξ v I J) (h' : ShiftPair ξ v I' J') :
    ShiftPair ξ v (I+I') (J+J') := by
  obtain ⟨F,hm,h1,h2⟩ := h
  obtain ⟨G,hg,g1,g2⟩ := h'
  exact ⟨F+G,hm.add hg,h1.add g1,h2.add g2⟩

theorem sub (h : ShiftPair ξ v I J) (h' : ShiftPair ξ v I' J') :
    ShiftPair ξ v (I-I') (J-J') := by
  obtain ⟨F,hm,h1,h2⟩ := h
  obtain ⟨G,hg,g1,g2⟩ := h'
  exact ⟨F-G,hm.sub hg,h1.sub g1,h2.sub g2⟩

theorem limit (h : ∀ n, ShiftPair ξ v (X n) (Y n))
    (hi : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (I ω)))
    (hj : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (J ω))) :
    ShiftPair ξ v I J := by
  choose F hm h1 h2 using h
  refine ⟨_,Measurable.liminf hm,?_,?_⟩
  · filter_upwards [hi,ae_all_iff.mpr h1] with ω hi he
    exact (hi.congr' (Eventually.of_forall he)).liminf_eq.symm
  · filter_upwards [hj,ae_all_iff.mpr h2] with ω hj he
    exact (hj.congr' (Eventually.of_forall he)).liminf_eq.symm

theorem inMeasure (h : ∀ n, ShiftPair ξ v (X n) (Y n))
    (hi : TendstoInMeasure P X atTop I) (hj : TendstoInMeasure P Y atTop J) :
    ShiftPair ξ v I J := by
  obtain ⟨k,hk,hi⟩ := hi.exists_seq_tendsto_ae
  obtain ⟨l,hl,hj⟩ := (hj.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  exact limit (fun n => h (k (l n))) (hi.mono fun _ h => h.comp hl.tendsto_atTop) hj

theorem joint {ι : Type*} [Countable ι] {F H : ι → Ω → ℝ}
    (h : ∀ i, ShiftPair ξ v (F i) (H i)) :
    IdentDistrib (fun ω i => F i ω) (fun ω i => H i ω) P P := by
  choose B hb h1 h2 using h
  have hn : IdentDistrib ξ.N (translated ξ v).N P P :=
    ⟨ξ.measurable.aemeasurable,(translated ξ v).measurable.aemeasurable,poissonTranslationLaw ξ v⟩
  have hc := hn.comp (Measurable.of_eval (f := fun M i => B i M) hb)
  have he : (fun ω i => F i ω) =ᵐ[P] ((fun M i => B i M) ∘ ξ.N) :=
    (ae_all_iff.mpr h1).mono fun _ h => funext h
  have he' : (fun ω i => H i ω) =ᵐ[P] ((fun M i => B i M) ∘ (translated ξ v).N) :=
    (ae_all_iff.mpr h2).mono fun _ h => funext h
  exact ((IdentDistrib.of_ae_eq hc.aemeasurable_fst he.symm).symm.trans hc).trans
    (IdentDistrib.of_ae_eq hc.aemeasurable_snd he'.symm)

theorem law (h : ShiftPair ξ v I J) : IdentDistrib I J P P := by
  obtain ⟨F,hf,h1,h2⟩ := h
  have hn : IdentDistrib ξ.N (translated ξ v).N P P :=
    ⟨ξ.measurable.aemeasurable,(translated ξ v).measurable.aemeasurable,poissonTranslationLaw ξ v⟩
  have hc := hn.comp hf
  exact ((IdentDistrib.of_ae_eq hc.aemeasurable_fst h1.symm).symm.trans hc).trans
    (IdentDistrib.of_ae_eq hc.aemeasurable_snd h2.symm)

end ShiftPair

theorem Equivariant.comp (h : Equivariant ξ v Z) {f : ℝ → ℝ} (hf : Measurable f) :
    Equivariant ξ v (f ∘ Z) := fun a => (h a).comp hf

theorem Equivariant.joint (h : Equivariant ξ v Z) {ι : Type*} [Countable ι] (z : ι → ST d) :
    IdentDistrib (fun ω i => pt Z (z i) ω) (fun ω i => pt Z (move v (z i)) ω) P P :=
  ShiftPair.joint fun i => h (z i)

end BJ2026
