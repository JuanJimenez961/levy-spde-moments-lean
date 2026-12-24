module

public import BJ2026.FourierConvention
public import BJ2026.AndersonSeries

/-!
# Angular frequency and the normalization of the spectral measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Real Topology
variable {d n : ℕ} {κ c : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {u v : Space d} {β s t q : ℝ} {D : PositiveBox d} {J : Dynamics}

/-- The spectral measure of the paper at angular frequency ξ. -/
def angularLaw (h : Space d → ℂ) : Measure (Space d) :=
  ENNReal.ofReal (((2*π)^d : ℝ)⁻¹) • spectralLaw (angularSymbol h)

theorem angularSymbol_meas (hm : Measurable h) : Measurable (angularSymbol h) :=
  hm.comp (show Measurable (fun u : Space d => (2*π:ℝ)⁻¹ • u) by fun_prop)

theorem angularSymbol_apply (h : Space d → ℂ) (u : Space d) :
    angularSymbol h ((2*π:ℝ) • u) = h u := by
  rw [angularSymbol,inv_smul_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]

theorem angularLaw_mp (hm : Measurable h) :
    MeasurePreserving (fun u : Space d => (2*π:ℝ) • u) (spectralLaw h) (angularLaw h) := by
  have hπ : 0 < 2*π := by positivity
  have hm' := angularSymbol_meas hm
  have hs : Measurable (fun u : Space d => (2*π:ℝ) • u) := by fun_prop
  refine ⟨hs,Measure.ext_of_lintegral _ (fun F hF => ?_)⟩
  rw [lintegral_map hF hs,angularLaw,lintegral_smul_measure,spectralLaw,spectralLaw,
    lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hm) (show Measurable (fun u => F ((2*π:ℝ) • u)) from hF.comp hs),
    lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hm') hF]
  have he := Measure.map_addHaar_smul (volume : Measure (Space d)) hπ.ne'
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hπ d))] at he
  rw [← lintegral_smul_measure,← he,lintegral_map ((symbolDensity_meas hm').mul hF) hs]
  simp only [Pi.mul_apply,symbolDensity,angularSymbol_apply]

instance angularLaw_sigma (h : Space d → ℂ) : SigmaFinite (angularLaw h) := by
  change SigmaFinite (Real.toNNReal (((2*π)^d : ℝ)⁻¹) • spectralLaw (angularSymbol h))
  infer_instance

theorem angularLaw_pi (hm : Measurable h) (n : ℕ) :
    MeasurePreserving (fun z : Fin n → Space d => fun i => (2*π:ℝ) • z i)
      (tensorMeasure (spectralLaw h) n) (tensorMeasure (angularLaw h) n) :=
  measurePreserving_pi (fun _ : Fin n => spectralLaw h) (fun _ => angularLaw h)
    (fun _ => angularLaw_mp hm)

theorem prefixFreq_angular (z : Fin n → Space d) (i : Fin n) :
    prefixFreq (fun j => (2*π:ℝ) • z j) i = (2*π:ℝ) • prefixFreq z i := by
  rw [prefixFreq,prefixFreq,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

theorem norm_angular (u : Space d) : ‖(2*π:ℝ) • u‖ = angular u := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*π),angular]

def PositiveBox.unitary (D : PositiveBox d) : PositiveBox d :=
  ⟨fun i => D.a i / (2*π),fun i => div_pos (D.pos i) (by positivity)⟩

theorem PositiveBox.preimage (D : PositiveBox d) :
    (fun u : Space d => (2*π:ℝ) • u) ⁻¹' D.region = D.unitary.region := by
  ext u
  have hπ : 0 < 2*π := by positivity
  change (∀ i, D.a i ≤ (2*π) * u i ∧ (2*π) * u i ≤ 2 * D.a i) ↔
    (∀ i, D.a i / (2*π) ≤ u i ∧ u i ≤ 2 * (D.a i / (2*π)))
  simp only [← mul_div_assoc,div_le_iff₀' hπ,le_div_iff₀' hπ]

def angularUpsilon (h : Space d → ℂ) (D : PositiveBox d) (q : ℝ) :=
  ∫⁻ ξ in D.region, (ENNReal.ofReal (q + ‖ξ‖^2))⁻¹ ∂angularLaw h

theorem angularUpsilon_eq (hm : Measurable h) (D : PositiveBox d) (q : ℝ) :
    angularUpsilon h D q = upsilon h D.unitary q := by
  have hg : Measurable (fun ξ : Space d => (ENNReal.ofReal (q + ‖ξ‖^2))⁻¹) := by fun_prop
  rw [angularUpsilon,← ((angularLaw_mp hm).restrict_preimage D.meas).lintegral_comp hg,
    D.preimage,spectralLaw,restrict_withDensity D.unitary.meas,
    lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hm)
      (show Measurable (fun u : Space d => (ENNReal.ofReal (q + ‖(2*π:ℝ) • u‖^2))⁻¹) by fun_prop)]
  apply lintegral_congr
  intro u
  rw [Pi.mul_apply,norm_angular,greenWeight,mul_comm]

/-- A nonnegative representative of the magnitude can have an infinite
value at the origin. The monotonicity is in each absolute coordinate. -/
def AngularDecreasing (h : Space d → ℂ) :=
  ∃ g : Space d → ℝ≥0∞, (fun ξ => ‖angularSymbol h ξ‖ₑ) =ᵐ[volume] g ∧
    ∀ u v : Space d, (∀ i, |u i| ≤ |v i|) → g v ≤ g u

theorem AngularDecreasing.density (h₀ : AngularDecreasing h) : CoordinateDecreasing h := by
  obtain ⟨g,hg,hg'⟩ := h₀
  have hπ : 0 < 2*π := by positivity
  refine ⟨fun u => (g ((2*π:ℝ) • u))^(2:ℝ),?_,fun u v huv => ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_smul volume hπ.ne').ae hg] with u hu
    change ‖angularSymbol h ((2*π:ℝ) • u)‖ₑ = g ((2*π:ℝ) • u) at hu
    rw [symbolDensity,← hu,angularSymbol_apply]
  · refine ENNReal.rpow_le_rpow (hg' _ _ (fun i => ?_)) zero_lt_two.le
    change |2*π*u i| ≤ |2*π*v i|
    rw [abs_mul (2*π) (u i),abs_mul (2*π) (v i)]
    exact mul_le_mul_of_nonneg_left (huv i) (abs_nonneg _)

end BJ2026
