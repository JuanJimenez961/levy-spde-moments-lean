module

public import BJ2026.PhysicalGrowth
public import BJ2026.KernelRepresentatives
public import BJ2026.DalangParameters
public import BJ2026.WaveMajorant

/-!
# Examples 15 to 18 with the actual powers and moment ranges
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


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

variable {h : Space d → ℂ} {c : Space d → ℝ} {W : ColoredFamily d Ω}

variable {u v : ℝ}

/-- The conclusions in a row of the two nonlinear tables. The solution
with drift has the stated moments. The exponent assertion uses zero drift. -/
structure NonlinearTable (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p u v : ℝ)
    (ξ : Noise d P) (e : Equation) : Prop where
  solution : ∃ Z, MildOn ξ G κ e Z ∧ UniformMoment P 2 Z ∧
    ∀ Y, MildOn ξ G κ e Y → UniformMoment P 2 Y →
      ∀ a, 0 ≤ a.1 → pt Z a =ᵐ[P] pt Y a
  moments : ∀ Z, MildOn ξ G κ e Z → UniformMoment P 2 Z → UniformMoment P p Z
  rates : 0 < u ∧ 0 < v ∧ TwoPowers (columnCost (detProfile G κ) p) (-u) (-v)
  admissible : ∀ᶠ β in atTop, β ∈ admissibleSet ξ.ν (detProfile G κ) e.σ p
  upper : e.b = 0 → ∀ Z, MildOn ξ G κ e Z → UniformMoment P 2 Z →
    ∀ x, lyapunov P p Z x / (p : EReal) ≤
      (sInf (admissibleSet ξ.ν (detProfile G κ) e.σ p) : ℝ)

theorem MomentRow.table [IsSFiniteKernel G] (r : MomentRow G κ p u v)
    (b : HypothesisB G h) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable G κ p u v ξ e := by
  have ha := r.admissible hw a₁.a.kernel.1 a₂.even a₂.nonneg e hm
  have B := b.data a₁.a a₂.nonneg a₂.even
  obtain ⟨Z,hz,hu,_,_,he⟩ := b.mild hw a₁ a₂ e
  refine ⟨⟨Z,hz,hu,he⟩,?_,r.column_rates a₁.a.kernel.1 a₂.even a₂.nonneg,ha,?_⟩
  · intro Y hY h
    exact (freeExtension_uniform _ _ e.η _).mp (solutionMoment hw B hY.extension
      ((freeExtension_uniform _ _ _ _).mpr h) r.order hm r.power.local)
  · intro hb Y hY h
    exact hY.upper hw B a₂.nonneg h hb r.order hm ha.exists

theorem heat_heat_table (hd : 0 < d) (ha : 0 < α) (hp : 2 ≤ p)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable (heatG d) (heat d (α/2)) p (p/2) 1 ξ e :=
  (heat_heat_row d ha hp).table (heat_hypothesis hd (heat_dalang d ha))
    (heat_A1 d ha) (.ordinary (heat_A2 d ha)) hw hm e

theorem heat_riesz_table (ha : max 0 ((d:ℝ)-2) < α) (hd : α < d)
    (hp : 2 ≤ p) (hu : p < (2*d+4)/(2*d-α))
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable (heatG d) (riesz d (α/2)) p
      (p/2*(1-(d-α)/2)) (1+d*(1-p)/2+α*p/4) ξ e := by
  obtain ⟨ha₀,ha₂⟩ := max_lt_iff.mp ha
  have hd₀ : 0 < d := by exact_mod_cast ha₀.trans hd
  exact (heat_riesz_row ha₀ hd ha₂ hp hu).table
    (heat_hypothesis hd₀ ((riesz_dalang_iff ha₀ hd).mpr ha))
    (riesz_A1 ha₀ hd) (.ordinary (riesz_A2 ha₀ hd)) hw hm e

theorem heat_bessel_table {ξ : Noise 1 P} (ha : 0 < α) (hp : 2 ≤ p) (hu : p < 3)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable (heatG 1) (bessel 1 (α/2)) p (p/4) ((3-p)/2) ξ e := by
  have D := (bessel_dalang_iff 1 ha).mpr (by norm_num; exact ha)
  exact (heat_bessel_row ha hp hu).table (heat_hypothesis (by decide) D)
    (bessel_A1 1 ha) (.ordinary (bessel_A2 1 ha)) hw hm e

theorem wave1_heat_table {ξ : Noise 1 P} (ha : 0 < α) (hp : 2 ≤ p)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable waveG1 (heat 1 (α/2)) p (3*p/2) (p+1) ξ e :=
  (wave_heat_row waveG1_mass ha hp).table (wave1_hypothesis (heat_dalang 1 ha))
    (heat_A1 1 ha) (.ordinary (heat_A2 1 ha)) hw hm e

theorem wave2_heat_table {ξ : Noise 2 P} (ha : 0 < α) (hp : 2 ≤ p)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable waveG2 (heat 2 (α/2)) p (3*p/2) (p+1) ξ e :=
  (wave_heat_row waveG2_mass ha hp).table (wave2_hypothesis (heat_dalang 2 ha))
    (heat_A1 2 ha) (.ordinary (heat_A2 2 ha)) hw hm e

theorem wave3_heat_table {ξ : Noise 3 P} (ha : 0 < α) (hp : 2 ≤ p)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable waveG3 (heat 3 (α/2)) p (3*p/2) (p+1) ξ e :=
  (wave_heat_row waveG3_mass ha hp).table (wave3_hypothesis (heat_dalang 3 ha))
    (heat_A1 3 ha) (.ordinary (heat_A2 3 ha)) hw hm e

theorem wave1_riesz_table {ξ : Noise 1 P} (ha : 0 < α) (hd : α < 1) (hp : 2 ≤ p)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable waveG1 (riesz 1 (α/2)) p (p*(α+2)/2) (2+α*p/2) ξ e := by
  have hd' : α < (↑(1:ℕ):ℝ) := by simpa using hd
  have D := (riesz_dalang_iff ha hd').mpr (by norm_num; exact ha)
  exact (wave1_riesz_row ha hd hp).table (wave1_hypothesis D)
    (riesz_A1 ha hd') (.ordinary (riesz_A2 ha hd')) hw hm e

theorem wave2_riesz_table {ξ : Noise 2 P} (ha : 0 < α) (hd : α < 2)
    (hp : 2 ≤ p) (hu : p < 4/(2-α))
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable waveG2 (riesz 2 (α/2)) p (p*(α+1)/2) (3+α*p/2-p) ξ e := by
  have hd' : α < (↑(2:ℕ):ℝ) := by simpa using hd
  have D := (riesz_dalang_iff ha hd').mpr (by norm_num; exact ha)
  exact (wave2_riesz_row ha hd hp hu).table (wave2_hypothesis D)
    (riesz_A1 ha hd') (.ordinary (riesz_A2 ha hd')) hw hm e

theorem wave1_bessel_table {ξ : Noise 1 P} (ha : 0 < α) (hp : 2 ≤ p)
    (hw : ξ.White) (hm : markMoment ξ.ν p ≠ ∞) (e : Equation) :
    NonlinearTable waveG1 (bessel 1 (α/2)) p p 2 ξ e := by
  have D := (bessel_dalang_iff 1 ha).mpr (by norm_num; exact ha)
  exact (wave1_bessel_row (half_pos ha) hp).table (wave1_hypothesis D)
    (bessel_A1 1 ha) (.ordinary (bessel_A2 1 ha)) hw hm e

end BJ2026
