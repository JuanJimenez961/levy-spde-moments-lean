module

public import BJ2026.ComplexPair

/-!
# Space-time tests and the complex linear extension of white noise
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : ST d → ℝ} {u v : ST d → ℂ} {X Y : Ω → ℝ} {Z W : Ω → ℂ}

structure WhiteTest (ξ : Noise d P) (f : ST d → ℝ) (X : Ω → ℝ) : Prop where
  meas : Measurable f
  mem : MemLp f 2 (base d)
  eval : ξ.IsIntegral (deterministic f) X

theorem whiteTest_exists (hw : ξ.White) (hm : Measurable f) (hf : MemLp f 2 (base d)) :
    ∃ X, WhiteTest ξ f X := by
  obtain ⟨X,_,hX,_⟩ := hw.exists_integral (ξ.deterministic_predictable hm)
    (ξ.deterministic_energy hf)
  exact ⟨X,hm,hf,hX⟩

theorem WhiteTest.unique (hx : WhiteTest ξ f X) (hy : WhiteTest ξ g Y)
    (he : f =ᵐ[base d] g) : X =ᵐ[P] Y :=
  hx.eval.congr_ae hy.eval (ξ.deterministic_predictable hx.meas)
    (ξ.deterministic_predictable hy.meas) (Measure.quasiMeasurePreserving_fst.ae he)

theorem WhiteTest.add (hx : WhiteTest ξ f X) (hy : WhiteTest ξ g Y) :
    WhiteTest ξ (fun z => f z + g z) (fun ω => X ω + Y ω) :=
  ⟨hx.meas.add hy.meas,hx.mem.add hy.mem,
    hx.eval.add hy.eval (ξ.deterministic_predictable hx.meas) (ξ.deterministic_predictable hy.meas)⟩

theorem WhiteTest.smul (hx : WhiteTest ξ f X) (c : ℝ) :
    WhiteTest ξ (fun z => c * f z) (fun ω => c * X ω) :=
  ⟨measurable_const.mul hx.meas,hx.mem.const_mul c,
    hx.eval.smul (ξ.deterministic_predictable hx.meas) c⟩

theorem WhiteTest.square (hx : WhiteTest ξ f X) (hw : ξ.White) :
    MemLp X 2 P := hw.memLp (ξ.deterministic_predictable hx.meas)
  (ξ.deterministic_energy hx.mem) hx.eval

theorem WhiteTest.centered (hx : WhiteTest ξ f X) (hw : ξ.White) :
    (∫ ω, X ω ∂P) = 0 := hw.mean_zero (ξ.deterministic_predictable hx.meas)
  (ξ.deterministic_energy hx.mem) hx.eval

theorem WhiteTest.pair (hx : WhiteTest ξ f X) (hy : WhiteTest ξ g Y) (hw : ξ.White) :
    (∫ ω, X ω * Y ω ∂P) = ξ.variance.toReal * ∫ z, f z * g z ∂base d :=
  hw.deterministic_covariance hx.meas hy.meas hx.mem hy.mem hx.eval hy.eval

structure ComplexWhiteTest (ξ : Noise d P) (u : ST d → ℂ) (Z : Ω → ℂ) : Prop where
  re : WhiteTest ξ (fun z => (u z).re) (fun ω => (Z ω).re)
  im : WhiteTest ξ (fun z => (u z).im) (fun ω => (Z ω).im)

theorem complexWhiteTest_exists (hw : ξ.White) (hm : Measurable u) (hu : MemLp u 2 (base d)) :
    ∃ Z, ComplexWhiteTest ξ u Z := by
  obtain ⟨X,hX⟩ := whiteTest_exists hw (Complex.continuous_re.measurable.comp hm) hu.re
  obtain ⟨Y,hY⟩ := whiteTest_exists hw (Complex.continuous_im.measurable.comp hm) hu.im
  exact ⟨fun ω => ⟨X ω,Y ω⟩,hX,hY⟩

theorem ComplexWhiteTest.unique (hz : ComplexWhiteTest ξ u Z) (hw : ComplexWhiteTest ξ v W)
    (he : u =ᵐ[base d] v) : Z =ᵐ[P] W := by
  filter_upwards [hz.re.unique hw.re (he.mono fun _ h => congrArg Complex.re h),
    hz.im.unique hw.im (he.mono fun _ h => congrArg Complex.im h)] with ω hr hi
  exact Complex.ext hr hi

theorem ComplexWhiteTest.add (hz : ComplexWhiteTest ξ u Z) (hw : ComplexWhiteTest ξ v W) :
    ComplexWhiteTest ξ (u + v) (Z + W) := ⟨hz.re.add hw.re,hz.im.add hw.im⟩

theorem ComplexWhiteTest.smul (hz : ComplexWhiteTest ξ u Z) (c : ℂ) :
    ComplexWhiteTest ξ (c • u) (c • Z) := by
  constructor
  · simpa only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,neg_mul,sub_eq_add_neg] using
      (hz.re.smul c.re).add (hz.im.smul (-c.im))
  simpa only [Pi.smul_apply,smul_eq_mul,Complex.mul_im] using (hz.im.smul c.re).add (hz.re.smul c.im)

theorem ComplexWhiteTest.mem (hz : ComplexWhiteTest ξ u Z) : MemLp u 2 (base d) :=
  memLp_from_parts hz.re.mem hz.im.mem

theorem ComplexWhiteTest.square (hz : ComplexWhiteTest ξ u Z) (hw : ξ.White) :
    MemLp Z 2 P := memLp_from_parts (hz.re.square hw) (hz.im.square hw)

theorem ComplexWhiteTest.centered (hz : ComplexWhiteTest ξ u Z) (hw : ξ.White) :
    (∫ ω, Z ω ∂P) = 0 := by
  have := ξ.isProbability
  have hi := (hz.square hw).integrable (by norm_num)
  exact Complex.ext ((integral_re hi).symm.trans (hz.re.centered hw))
    ((integral_im hi).symm.trans (hz.im.centered hw))

theorem ComplexWhiteTest.pair (hz : ComplexWhiteTest ξ u Z) (hw : ComplexWhiteTest ξ v W)
    (hξ : ξ.White) :
    (∫ ω, Z ω * conj (W ω) ∂P) = (ξ.variance.toReal : ℂ) * ∫ z, u z * conj (v z) ∂base d :=
  complex_pair hz.mem hw.mem (hz.square hξ) (hw.square hξ) (hz.re.pair hw.re hξ)
    (hz.re.pair hw.im hξ) (hz.im.pair hw.re hξ) (hz.im.pair hw.im hξ)

theorem ComplexWhiteTest.isometry (hz : ComplexWhiteTest ξ u Z) (hξ : ξ.White) :
    (∫ ω, ‖Z ω‖^2 ∂P) = ξ.variance.toReal * ∫ z, ‖u z‖^2 ∂base d := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← complex_norm_pair,← complex_norm_pair,hz.pair hz hξ]

end BJ2026
