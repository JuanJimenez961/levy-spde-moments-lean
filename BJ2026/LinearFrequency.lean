module

public import BJ2026.SpatialCases
public import BJ2026.ReflectedSymbol

/-!
# Definition 3 as the deterministic colored integral of a reflected Green distribution
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h u v : Space d → ℂ} {g : ℝ → Space d → ℂ}
    {D : ST d → ℝ} {a z : ST d} {x : Space d} {s t : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {V : LevyIntegration.Field d Ω}

def lagSymbol (g : ℝ → Space d → ℂ) (a z : ST d) :=
  if z.1 ∈ Ioo 0 a.1 then phase a.2 z.2 * g (a.1-z.1) (-z.2) else 0

theorem lagSymbol_meas (hg : Measurable (Function.uncurry g)) (a : ST d) :
    Measurable (lagSymbol g a) :=
  Measurable.ite (measurable_fst measurableSet_Ioo)
    ((phase_continuous.measurable.comp (measurable_const.prodMk measurable_snd)).mul
      (hg.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd.neg))) measurable_const

theorem FourierColumn.lag_transform (b : FourierColumn g h D)
    (he : ∀ᵐ w ∂volume, h (-w) = h w) (a : ST d) :
    SpatialTransform (fun z => (columnLag D a z:ℂ)) (weightedFreq h (lagSymbol g a)) := by
  filter_upwards [lag_flip_ae a.1 b.transform] with s hs
  by_cases hs' : s ∈ Ioo 0 a.1
  · refine ((hs hs').sub_left a.2).congr ?_ ?_
    · exact EventuallyEq.of_eq (funext fun x => by
        simp only [columnLag,hs',ite_true]; rfl)
    filter_upwards [he] with w hw
    simp only [weightedFreq,lagSymbol,hs',ite_true,hw,mul_assoc]
  · simp only [columnLag,lagSymbol,weightedFreq,hs',ite_false,Complex.ofReal_zero,zero_mul]
    exact ⟨locallyIntegrable_zero,locallyIntegrable_zero,fun φ => by simp⟩

theorem FourierColumn.lag_mem (b : FourierColumn g h D) (hh : Measurable h)
    (hg : Measurable (Function.uncurry g)) (he : ∀ᵐ w ∂volume, h (-w) = h w) (a : ST d) :
    MemLp (lagSymbol g a) 2 (dt.prod (spectralLaw h)) := by
  apply (weightedFreq_mem hh (lagSymbol_meas hg a)).mp
  exact ((b.lag_transform he a).memLp
    (Complex.continuous_ofReal.measurable.comp (columnLag_meas b.meas a))
    (weightedFreq_meas hh (lagSymbol_meas hg a))).mp ((b.local.mem a).ofReal (K := ℂ))

theorem multiplier_hermitian_iff (B : SpectralPair κ h) (v : Space d → ℂ) :
    (∀ᵐ w ∂volume, v (-w)*h (-w) = conj (v w*h w)) ↔
      ∀ᵐ w ∂spectralLaw h, v (-w) = conj (v w) := by
  refine ⟨fun e => ?_,spectral_multiplier_real B⟩
  rw [spectralLaw,ae_withDensity_iff (symbolDensity_meas B.symbol.1)]
  filter_upwards [e,B.hermitian] with w hw he hn
  rw [he,map_mul] at hw
  exact mul_right_cancel₀ (by simpa [symbolDensity] using hn : conj (h w) ≠ 0) hw

theorem FourierColumn.lag_hermitian (b : FourierColumn g h D) (B : SpectralPair κ h)
    (hg : Measurable (Function.uncurry g)) (he : ∀ᵐ w ∂volume, h (-w) = h w) (a : ST d) :
    HermitianRep dt (spectralLaw h) (lagSymbol g a) := by
  have hm := lagSymbol_meas hg a
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp reflectFreq_meas)
    (Complex.continuous_conj.measurable.comp hm))).mpr ?_
  filter_upwards [b.lag_transform he a,spatial_square_ae
    (weightedFreq_meas B.symbol.1 hm) ((weightedFreq_mem B.symbol.1 hm).mpr
      (b.lag_mem B.symbol.1 hg he a))] with t ht hi
  exact (multiplier_hermitian_iff B (fun u => lagSymbol g a (t,u))).mp
    (WeakTransform.real_symm (k := fun y => columnLag D a (t,y)) ht hi)

theorem LinearSolution.deterministic (s : LinearSolution ξ D V) (b : FourierColumn g h D)
    (he : ∀ᵐ w ∂volume, h (-w) = h w) (a : ST d) :
    RealDeterministic ξ h (lagSymbol g a) (pt V a) := by
  have ht : WhiteTest ξ (columnLag D a) (pt V a) :=
    ⟨columnLag_meas b.meas a,b.local.mem a,s a⟩
  exact ⟨fun z => (columnLag D a z:ℂ),Complex.continuous_ofReal.measurable.comp ht.meas,
    ⟨ht,by simpa using ht.smul 0⟩,b.lag_transform he a⟩

theorem linear_deterministic_solution (hw : ξ.White) (A : A1 κ h f) (B : SpatialA2 κ h f)
    (b : LinearSymbol g h) :
    ∃ D V, FourierColumn g h D ∧ ξ.Predictable V ∧ LinearSolution ξ D V ∧
      MeanContinuous P V ∧ (∀ v, Equivariant ξ v V) ∧
      ∀ a, MemLp (lagSymbol g a) 2 (dt.prod (spectralLaw h)) ∧
        HermitianRep dt (spectralLaw h) (lagSymbol g a) ∧
        RealDeterministic ξ h (lagSymbol g a) (pt V a) := by
  obtain ⟨D,V,hd,hp,hs,hc,he⟩ := linear_solution hw b
  exact ⟨D,V,hd,hp,hs,hc,he,fun a =>
    ⟨hd.lag_mem b.color b.meas (B.even_ae A) a,hd.lag_hermitian A.a b.meas (B.even_ae A) a,
      hs.deterministic hd (B.even_ae A) a⟩⟩

theorem linear_iff_deterministic (hw : ξ.White) (b : FourierColumn g h D)
    (hh : Measurable h) (hg : Measurable (Function.uncurry g))
    (he : ∀ᵐ w ∂volume, h (-w) = h w) :
    LinearSolution ξ D V ↔ ∀ a, RealDeterministic ξ h (lagSymbol g a) (pt V a) := by
  refine ⟨fun s => s.deterministic b he, fun hV a => ?_⟩
  obtain ⟨U,hU⟩ := linear_exists hw b.local
  have eq := (hU.deterministic b he a).unique (hV a) hh (lagSymbol_meas hg a)
    (lagSymbol_meas hg a) EventuallyEq.rfl
  exact ⟨(hU a).1,(hU a).2.congr_right eq⟩

end BJ2026
