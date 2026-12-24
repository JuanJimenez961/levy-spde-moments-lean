module

public import BJ2026.PastCoefficient
public import BJ2026.JumpWindow
public import BJ2026.Rosenthal

/-!
# Elementary white integrals, compensated representation and predictable bracket
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

variable {I J₀ B₀ : Ω → ℝ} {c : ℝ}

theorem elementary_white (hx : TestIntegral ξ D.unitTest X)
    (hst : s ≤ t) (hb : Measurable[ξ.F s] B₀) (hc : ∀ ω, |B₀ ω| ≤ c) :
    ξ.IsIntegralProcess (randomBlock s t D.region B₀)
      (fun u ω => B₀ ω * (X (min u t) ω - X (min u s) ω)) := by
  intro u
  let f := intervalTest (min u s) (min u t) D.unitTest
  have hi : WhiteTest ξ f (fun ω => X (min u t) ω - X (min u s) ω) :=
    hx.increment (min_le_min le_rfl hst)
  have h₀ : ∀ z : ST d × Ω, z.1.1 ≤ (s:ℝ) → deterministic f z = 0 := by
    intro z hz
    simp only [deterministic,f,intervalTest,indicator,mem_Ioc,NNReal.coe_min,min_lt_iff,le_min_iff]
    split <;> grind
  have e : upTo u (randomBlock s t D.region B₀) =
      fun z => B₀ z.2 * deterministic f z := by
    ext1 z
    have hs := s.coe_nonneg
    simp only [upTo,randomBlock,f,intervalTest,deterministic,NoiseSet.unitTest,indicator,
      mem_ofPred_eq,mem_Ioc,mem_prod,Pi.one_apply,NNReal.coe_min,min_lt_iff,le_min_iff]
    split_ifs <;> simp <;> grind
  rw [e]
  exact bounded_pullout (ξ.deterministic_predictable hi.meas) hi.eval h₀ hb hc

/-- One càdlàg process realizes both integrals on the whole time axis. -/
theorem white_integral (hw : ξ.White) (hh : ξ.Predictable H)
    (he : LocallySquareIntegrable H P) :
    ∃ X : ℝ≥0 → Ω → ℝ, ξ.IsIntegralProcess H X ∧ Martingale X ξ.F P ∧
      (∀ ω, IsCadlag fun t => X t ω) ∧
      IsStronglyPredictable ξ.F (ξ.varianceProcess H) ∧
      (∀ᵐ ω ∂P, ξ.varianceProcess H 0 ω = 0 ∧
        Monotone (fun t => ξ.varianceProcess H t ω) ∧
        Continuous (fun t => ξ.varianceProcess H t ω)) ∧
      Martingale (fun t ω => X t ω ^ 2 - ξ.varianceProcess H t ω) ξ.F P ∧
      ∀ t, ξ.CompensatedL2 (jump (upTo t H)) (X t) ∧ MemLp (X t) 2 P ∧
        (∫ ω, X t ω ∂P) = 0 ∧
        moment P 2 (X t) = markMoment ξ.ν 2 * fieldEnergy (upTo t H) P := by
  obtain ⟨X,hX,hm,h₂,hc,hs,_⟩ := hw.cadlag_martingale hh he
  exact ⟨X,hX,hm,hc,hh.varianceProcess_predictable,varianceProcess_paths hh he,hs,
    fun t => ⟨(hw.integral_iff (hh.upTo t) (he t)).mp (hX t),h₂ t,
      hw.mean_zero (hh.upTo t) (he t) (hX t),hw.energy_eq (hh.upTo t) (he t) (hX t)⟩⟩

end BJ2026
