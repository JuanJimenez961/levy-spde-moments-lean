module

public import BJ2026.ShiftStep

/-!
# Lemma 5.3. Joint stationarity of the solution with its noise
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


variable {X : ColoredFamily d Ω} {V : ℕ → LevyIntegration.Field d Ω}

def jointSample {n m : ℕ} (Z : LevyIntegration.Field d Ω) (X : ColoredFamily d Ω)
    (z : Fin n → ST d) (D : Fin m → NoiseSet d) (t : Fin m → ℝ≥0) (ω : Ω) :
    Fin n ⊕ Fin m → ℝ := Sum.elim (fun i => Z (z i,ω)) (fun i => X (D i) (t i) ω)

/-- Property (S), with the two finite lists allowed to have different lengths. -/
def PropertyS (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (X : ColoredFamily d Ω) :=
  ∀ v : Space d, ∀ {n m : ℕ} (z : Fin n → ST d) (D : Fin m → NoiseSet d)
    (t : Fin m → ℝ≥0), (∀ i, 0 ≤ (z i).1) →
    IdentDistrib (jointSample Z X z D t)
      (jointSample Z X (move v ∘ z) (fun i => (D i).plus v) t) P P

def SpatialLaw (P : Measure Ω) (Z : LevyIntegration.Field d Ω) :=
  ∀ v : Space d, ∀ {n : ℕ} (z : Fin n → ST d),
    IdentDistrib (fun ω i => Z (z i,ω)) (fun ω i => Z (move v (z i),ω)) P P

theorem property_of_shift (h : ∀ v, Equivariant ξ v Z)
    (hx : IsColored ξ κ X) (hk : Measurable κ) : PropertyS P Z X := by
  intro v n m z D t _
  refine ShiftPair.joint (ξ := ξ) (v := v)
    (F := fun i ω => jointSample Z X z D t ω i)
    (H := fun i ω => jointSample Z X (move v ∘ z) (fun i => (D i).plus v) t ω i) ?_
  rintro (i|i)
  · exact h v (z i)
  · exact hx.pair hk v (D i) (t i)

theorem ShiftPair.mul {I' J' : Ω → ℝ} (h : ShiftPair ξ v I J)
    (h' : ShiftPair ξ v I' J') : ShiftPair ξ v (I*I') (J*J') := by
  obtain ⟨F,hm,h1,h2⟩ := h
  obtain ⟨G,hg,g1,g2⟩ := h'
  exact ⟨F*G,hm.mul hg,h1.mul g1,h2.mul g2⟩

theorem spatial_stationary (h : ∀ v, Equivariant ξ v Z) (hz : Regular ξ Z) (s : ℝ) :
    Stationary P (timeSlice Z s) (fun y => uncentered P Z (s,y)) := by
  refine ⟨hz.pred.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd),
    fun y => hz.bound.mem hz.pred.measurable (s,y),fun y z => ?_⟩
  have he := ((h (-z) (s,y)).mul (h (-z) (s,z))).law.integral_eq
  simpa only [timeSlice,uncentered,Pi.mul_apply,pt,move,sub_eq_add_neg,add_neg_cancel]
    using he

theorem hypA_of_shift (h : ∀ v, Equivariant ξ v Z) (hz : Regular ξ Z) :
    HypothesisA P Z (fun s y => uncentered P Z (s,y)) :=
  ae_of_all _ (spatial_stationary h hz)

variable [IsSFiniteKernel G]

theorem Picard.equivariant (h : Picard ξ G κ e V) (hk : Measurable κ)
    (v : Space d) (n : ℕ) : Equivariant ξ v (V n) := by
  induction n with
  | zero =>
    rw [h.start]
    exact fun _ => ShiftPair.constant ξ v e.η
  | succ n ih => exact (h.step n).equivariant hk (h.regular n) ih

theorem Mild.equivariant (h : Mild ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hz : UniformMoment P 2 Z) (v : Space d) : Equivariant ξ v Z := by
  obtain ⟨V,hv⟩ := picard_exists hw b e
  have he := h.eq_limit hz hw b hv
  intro a
  exact (ShiftPair.limit (fun n => hv.equivariant b.meas v n a) (hv.ae hw b a)
    (hv.ae hw b (move v a))).congr (he _) (he _)

theorem jointStationary (hw : ξ.White) (b : KernelData G κ) (h : Mild ξ G κ e Z)
    (hz : UniformMoment P 2 Z) (hx : IsColored ξ κ X) :
    PropertyS P Z X ∧ SpatialLaw P Z ∧ HypothesisA P Z (fun s y => uncentered P Z (s,y)) := by
  have he := h.equivariant hw b hz
  exact ⟨property_of_shift he hx b.meas,fun v _ z => (he v).joint z,
    hypA_of_shift he (h.regular hz hw b)⟩

theorem noiseCoefficient_stationary (hw : ξ.White) (b : KernelData G κ)
    (h : Mild ξ G κ e Z) (hz : UniformMoment P 2 Z) :
    HypothesisA P (e.σ ∘ Z) (fun s y => uncentered P (e.σ ∘ Z) (s,y)) :=
  hypA_of_shift (fun v => (h.equivariant hw b hz v).comp e.noiseLip.continuous.measurable)
    ((h.regular hz hw b).comp e.noiseLip)

end BJ2026
