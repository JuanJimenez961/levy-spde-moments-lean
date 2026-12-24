module

public import BJ2026.GreenMeasure
public import BJ2026.SpatialJ

/-!
# Uniqueness of the spectral measure in assumption A3
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

variable {μ : Measure (Space d)} {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

variable {τ : Measure (Space d)} {p : ℝ} {f v : Space d → ℝ}

theorem measure_eq_of_schwartz [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts τ]
    (h : ∀ φ : 𝓢(Space d,ℂ), (∫ x, φ x ∂μ) = ∫ x, φ x ∂τ) : μ = τ := by
  refine Measure.OuterRegular.ext_isOpen_isBounded fun D hD hB => ?_
  obtain ⟨u,hs,hc,hb,hl⟩ := open_approx hD
  obtain ⟨b,hd,hk,hn,he⟩ := nonneg_cutoff hB
  have hlim (m : Measure (Space d)) [IsFiniteMeasureOnCompacts m] :
      Tendsto (fun n => ∫ x, b x * u n x ∂m) atTop (𝓝 (m.real D)) := by
    have hi := hd.continuous.integrable_of_hasCompactSupport (μ := m) hk
    have ht (x) : Tendsto (fun n => b x * u n x) atTop
        (𝓝 (D.indicator (fun _ => (1:ℝ)) x)) := by
      have ht := (hl x).const_mul (b x)
      by_cases hx : x ∈ D
      · simpa only [he x hx,one_mul] using ht
      · simpa only [indicator_of_notMem hx,mul_zero] using ht
    have hh := tendsto_integral_of_dominated_convergence (μ := m) b
      (fun n => (hd.continuous.mul (hs n).continuous).aestronglyMeasurable) hi
      (fun n => ae_of_all _ fun x => by
        rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hn x)]
        exact mul_le_of_le_one_right (hn x) (hb n x)) (ae_of_all _ ht)
    simpa [integral_indicator hD.measurableSet] using hh
  have e (n) : (∫ x, b x * u n x ∂μ) = ∫ x, b x * u n x ∂τ := by
    let φ := postcompCLM Complex.ofRealCLM
      ((hk.mul_right (f' := u n)).toSchwartzMap (hd.mul (hs n)))
    have hφ (x) : φ x = ((b x * u n x : ℝ) : ℂ) := rfl
    simpa only [hφ,integral_complex_ofReal,Complex.ofReal_inj] using h φ
  apply (ENNReal.toReal_eq_toReal_iff' hB.measure_lt_top.ne hB.measure_lt_top.ne).mp
  exact tendsto_nhds_unique ((hlim μ).congr (fun n => e n)) (hlim τ)

theorem A3.unique (A : A3 κ p μ) (B : A3 κ p τ) : μ = τ := by
  let _ := A.spectrum
  let _ := B.spectrum
  let _ := tempered_finite_compacts μ
  let _ := tempered_finite_compacts τ
  exact measure_eq_of_schwartz fun φ => (A.test φ).symm.trans (B.test φ)

theorem A3.two (A : A3 κ 2 τ) (H : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) :
    τ = spectralLaw h :=
  A.unique (H.power_two hn)

end BJ2026
