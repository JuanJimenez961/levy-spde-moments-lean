module

public import BJ2026.PredictableMeasure

/-!
# Plancherel for pairs of elementary fields with predictable coefficients
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap MeasurableSpace
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {D E : Set (Space d)}

def blockColumn (κ : Space d → ℝ) (D : Set (Space d)) :=
  spConv κ volume (D.indicator (fun _ => 1))

theorem blockColumn_complex (κ : Space d → ℝ) (D : Set (Space d)) :
    cConv volume (D.indicator (fun _ => (1:ℂ))) (complexify κ) =
      complexify (blockColumn κ D) := by
  rw [blockColumn,← cConv_real]
  congr 1
  funext x
  by_cases h : x ∈ D <;> simp [complexify,h]

theorem blockColumn_pair (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (hd : D ∈ boundedBorel d) (he : E ∈ boundedBorel d) :
    (∫ u, indicatorFT E u * conj (indicatorFT D u) ∂spectralLaw h) =
      (↑(∫ y, blockColumn κ E y * blockColumn κ D y) : ℂ) := by
  obtain ⟨u,v,h₁⟩ := indicatorConvolution B.a B.b hn hd.1 hd.2
  obtain ⟨w,z,h₂⟩ := indicatorConvolution B.a B.b hn he.1 he.2
  have ha := fourierPair h₁ h₂
  rw [L2.inner_def,L2.inner_def] at ha
  rw [spectralLaw_integral B.a.symbol.1,indicatorFT_eq he.1,indicatorFT_eq hd.1,
    ← integral_complex_ofReal]
  refine Eq.trans ?_ (ha.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [v.coeFn_toLp,z.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply,hx,hy,map_mul,Complex.ofReal_pow,← Complex.mul_conj']
    ring
  · refine integral_congr_ae ?_
    filter_upwards [u.coeFn_toLp,w.coeFn_toLp] with x hx hy
    rw [hx,hy]
    simp only [RCLike.inner_apply,blockColumn_complex,complexify,Complex.conj_ofReal,
      Complex.ofReal_mul]

def physicalVector (b : CellDomain ξ κ (fun _ => 1)) (i : PredCell ξ) :=
  b.generator (physicalCell i)

def timeCoeff {I : Type*} (A : Set I) := A.indicator (fun _ => (1:ℝ))

theorem timeCoeff_meas {I : Type*} [MeasurableSpace I] {A : Set I} (ha : MeasurableSet A) :
    Measurable (timeCoeff A) := measurable_const.indicator ha

theorem elementary_lift (κ : Space d → ℝ) (i : PredCell ξ) (z : ST d × Ω) :
    lift (spaceVolume d) κ ((physicalCell i).val.indicator (fun _ => 1)) z =
      timeCoeff i.1.val (predCoordinates ξ z).1 * blockColumn κ i.2.val z.1.2 := by
  rw [lift,blockColumn,spConv,← integral_const_mul]
  change (∫ y, liftIntegrand κ _ z y) = _
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases ht : predSelect ξ (z.1.1,z.2) ∈ i.1.val <;> by_cases hy : y ∈ i.2.val <;>
    simp [liftIntegrand,timeCoeff,physicalCell,predCoordinates,mem_preimage,ht,hy]

theorem physicalVector_apply (b : CellDomain ξ κ (fun _ => 1)) (i : PredCell ξ) :
    ⇑(physicalVector b i) =ᵐ[(base d).prod P] fun z =>
      timeCoeff i.1.val (predCoordinates ξ z).1 * blockColumn κ i.2.val z.1.2 :=
  (b _ (physicalCell i).property).memLp.coeFn_toLp.trans
    (EventuallyEq.of_eq (funext (elementary_lift κ i)))

theorem physicalVector_pair (b : CellDomain ξ κ (fun _ => 1)) (i j : PredCell ξ) :
    ⟪physicalVector b i,physicalVector b j⟫ =
      (∫ w, timeCoeff j.1.val w * timeCoeff i.1.val w ∂predLaw ξ) *
        ∫ x, blockColumn κ j.2.val x * blockColumn κ i.2.val x := by
  let a := fun w => timeCoeff j.1.val w * timeCoeff i.1.val w
  let g := fun x => blockColumn κ j.2.val x * blockColumn κ i.2.val x
  have hk := (b _ (physicalCell i).property).kernel
  have ha : Measurable a := (timeCoeff_meas ((predBase ξ).meas j.1.property)).mul
    (timeCoeff_meas ((predBase ξ).meas i.1.property))
  have hg : Measurable g :=
    (spConv_meas volume hk (timeCoeff_meas j.2.property.1)).mul
      (spConv_meas volume hk (timeCoeff_meas i.2.property.1))
  have hp := predCoordinates_preserving ξ
  rw [L2.inner_def,← integral_prod_mul a g,← hp.map_eq,
    integral_map hp.measurable.aemeasurable (show Measurable
      (fun z : PredSite ξ × Space d => a z.1 * g z.2) from
      (ha.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [physicalVector_apply b i,physicalVector_apply b j] with z hi hj
  simp only [hi,hj,a,g,Real.inner_apply,predCoordinates]
  ring

theorem freqBlock_factors (i : PredCell ξ) (z : PredSite ξ × Space d) :
    freqBlock i.1.val i.2.val z = (timeCoeff i.1.val z.1 : ℂ) * indicatorFT i.2.val z.2 := by
  by_cases h : z.1 ∈ i.1.val <;> simp [timeCoeff,freqBlock,h]

theorem cell_gram (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) :
    Gram (physicalVector b) (specVector (predBase ξ) B hn) 1 := by
  have := B.neg_spectral
  refine ⟨zero_lt_one,fun i j => ?_⟩
  rw [one_mul,physicalVector_pair,← Complex.ofReal_inj,← hermitian_inner
    (specVector_symmetry (predBase ξ) B hn i) (specVector_symmetry (predBase ξ) B hn j),
    L2.inner_def,Complex.ofReal_mul,← blockColumn_pair B hn i.2.property j.2.property,
    ← integral_complex_ofReal,← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [specVector_apply (predBase ξ) B hn i,
    specVector_apply (predBase ξ) B hn j] with z hi hj
  rw [hi,hj,freqBlock_factors i,freqBlock_factors j,RCLike.inner_apply,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem physicalVector_span (b : CellDomain ξ κ (fun _ => 1)) :
    closedSpan (physicalVector b) = b.completion := by
  have he : range (physicalVector b) = range b.generator :=
    (physicalCell_surjective ξ).range_comp _
  unfold CellDomain.completion closedSpan
  rw [he]

end BJ2026
