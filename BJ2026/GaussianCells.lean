module

public import BJ2026.GaussianWhite
public import BJ2026.TensorProduct

/-!
# Elementary predictable integrals against the given Gaussian random measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

structure GaussianCell (w : GaussianWhite d P) where
  start : ℝ≥0
  event : Set Ω
  past : MeasurableSet[w.F start] event
  region : Set (ST d)
  meas : MeasurableSet region
  finite : base d region ≠ ∞
  future : ∀ z ∈ region, (start:ℝ) < z.1

namespace GaussianCell
variable (U V : GaussianCell w)

theorem event_meas : MeasurableSet U.event := w.F.le _ _ U.past

theorem product_finite : (base d).prod P (U.region ×ˢ U.event) ≠ ∞ := by
  let _ := w.probability
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top U.finite (measure_ne_top _ _)

def input : WhiteL2 d P :=
  indicatorConstLp 2 (U.meas.prod U.event_meas) U.product_finite (1:ℝ)

def integral := U.event.indicator (w.W U.region)

theorem square : MemLp U.integral 2 P :=
  (w.square _ U.meas U.finite).indicator U.event_meas.nullMeasurableSet

def output : Lp ℝ 2 P := U.square.toLp _

theorem centered : ∫ ω, U.integral ω ∂P = 0 := by
  have h := w.future_mean U.meas U.finite U.future
    ((measurable_const (a := (1:ℝ))).indicator U.past)
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans h
  by_cases hω : ω ∈ U.event <;> simp [integral,hω]

theorem inner_input :
    ⟪U.input,V.input⟫ = P.real (U.event ∩ V.event) * (base d).real (U.region ∩ V.region) := by
  let _ := w.probability
  rw [input,input,inner_indicator_pair,prod_inter_prod,Measure.prod_prod,ENNReal.toReal_mul,
    mul_comm,measureReal_def,measureReal_def]

theorem ordered_inner (ht : U.start ≤ V.start) :
    ⟪U.output,V.output⟫ = ⟪U.input,V.input⟫ := by
  rw [output,output,inner_toLp,inner_input,
    ← w.cross U.meas V.meas U.finite V.finite V.future
      ((w.F.mono ht _ U.past).inter V.past),← integral_indicator
        (U.event_meas.inter V.event_meas)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hu : ω ∈ U.event <;> by_cases hv : ω ∈ V.event <;> simp [integral,hu,hv]

theorem isometry : ⟪U.output,V.output⟫ = ⟪U.input,V.input⟫ := by
  rcases le_total U.start V.start with h|h
  · exact U.ordered_inner V h
  rw [real_inner_comm,real_inner_comm V.input]
  exact V.ordered_inner U h

end GaussianCell

namespace GaussianWhite
variable (w : GaussianWhite d P)

abbrev predictableSpace := closedSpan (GaussianCell.input (w := w))

theorem isometry : Gram (GaussianCell.input (w := w)) GaussianCell.output 1 :=
  ⟨zero_lt_one,fun U V => by rw [one_mul,U.isometry V]⟩

def integral : WhiteL2 d P →L[ℝ] Lp ℝ 2 P := w.isometry.realize

theorem elementary (U : GaussianCell w) : w.integral U.input = U.output :=
  w.isometry.realize_generator U

theorem polarized {X Y : WhiteL2 d P} (hx : X ∈ w.predictableSpace) (hy : Y ∈ w.predictableSpace) :
    ⟪w.integral X,w.integral Y⟫ = ⟪X,Y⟫ := by
  simpa only [one_mul,integral] using w.isometry.realize_inner hx hy

theorem integral_centered (X : WhiteL2 d P) : (∫ ω, w.integral X ω ∂P) = 0 := by
  let _ := w.probability
  let I := (memLp_const (μ := P) (p := 2) (1:ℝ)).toLp _
  have he : ⟪w.integral X,I⟫ = 0 := by
    refine inner_zero_span (fun U => ?_) (w.isometry.realize_mem X)
    unfold I
    rw [GaussianCell.output,inner_toLp]
    simpa only [mul_one] using U.centered
  have hi : ⇑I =ᵐ[P] fun _ => 1 := (memLp_const _).coeFn_toLp
  rw [L2.inner_def] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [hi] with ω hω
  simp [hω]

end GaussianWhite

end BJ2026
