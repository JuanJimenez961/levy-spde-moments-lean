module

public import BJ2026.SpatialCases
public import BJ2026.PhysicalTime
public import BJ2026.Stationarity
public import BJ2026.Exponent
public import BJ2026.SpatialRepresentative

/-!
# Theorems 5.1 and 5.3 on the physical time interval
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

/-- Spatial stationarity for finite lists of nonnegative times. -/
def SpatialLawOn (P : Measure Ω) (Z : LevyIntegration.Field d Ω) :=
  ∀ v : Space d, ∀ {n : ℕ} (z : Fin n → ST d), (∀ i, 0 ≤ (z i).1) →
    IdentDistrib (fun ω i => Z (z i,ω)) (fun ω i => Z (move v (z i),ω)) P P

theorem SpatialLaw.onNonneg (s : SpatialLaw P Z) : SpatialLawOn P Z :=
  fun v _ z _ => s v z

theorem SpatialLawOn.moment (s : SpatialLawOn P Z) (ht : 0 ≤ t)
    (p : ℝ) (x y : Space d) : BJ2026.moment P p (pt Z (t,x)) = BJ2026.moment P p (pt Z (t,y)) := by
  have hd : IdentDistrib (pt Z (t,x)) (pt Z (t,y)) P P := by
    simpa only [pt,Function.comp_def,move,add_sub_cancel] using!
      (s (y-x) (fun _ : Fin 1 => (t,x)) (fun _ => ht)).comp (measurable_pi_apply 0)
  exact (hd.comp (show Measurable (fun r : ℝ => ‖r‖ₑ ^ p) by fun_prop)).lintegral_eq

theorem SpatialLawOn.lyapunov (s : SpatialLawOn P Z) (p : ℝ) (x y : Space d) :
    BJ2026.lyapunov P p Z x = BJ2026.lyapunov P p Z y := by
  apply limsup_congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [scaledLog,s.moment ht p x y]

theorem freeExtension_lyapunov (P : Measure Ω) (p η : ℝ)
    (Z : LevyIntegration.Field d Ω) (x : Space d) :
    lyapunov P p (freeExtension η Z) x = lyapunov P p Z x := by
  apply limsup_congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [scaledLog,freeExtension_pt Z η (a := (t,x)) ht]

theorem freeExtension_weak (P : Measure Ω) (η : ℝ) (Z : LevyIntegration.Field d Ω) :
    WeaklyIntermittent P (freeExtension η Z) ↔ WeaklyIntermittent P Z := by
  simp only [WeaklyIntermittent,freeExtension_lyapunov]

variable [IsSFiniteKernel G]

theorem HypothesisB.mild (b : HypothesisB G h) (hw : ξ.White) (a₁ : A1 κ h c)
    (a₂ : SpatialA2 κ h c) (e : Equation) :
    ∃ Z : LevyIntegration.Field d Ω, MildOn ξ G κ e Z ∧ UniformMoment P 2 Z ∧
      (∀ x, pt Z (0,x) =ᵐ[P] (fun _ => e.η)) ∧
      (∃ F : ST d → Lp ℝ 2 P, ContinuousOn F {a | 0 ≤ a.1} ∧
        ∀ a, 0 ≤ a.1 → (F a : Ω → ℝ) =ᵐ[P] pt Z a) ∧
      ∀ Y, MildOn ξ G κ e Y → UniformMoment P 2 Y →
        ∀ a, 0 ≤ a.1 → pt Z a =ᵐ[P] pt Y a := by
  have D := b.data a₁.a a₂.nonneg a₂.even
  obtain ⟨Z,hz,hb,⟨F,hF,he⟩,_⟩ := mildExistUnique hw D e
  exact ⟨Z,hz.onNonneg,hb,hz.onNonneg.initial,⟨F,hF.continuousOn,fun a _ => he a⟩,
    fun _ hy hu _ ha => hz.onNonneg.unique hy hw D hb hu ha⟩

theorem MildOn.continuous (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hz : UniformMoment P 2 Z) :
    ∃ F : ST d → Lp ℝ 2 P, ContinuousOn F {a | 0 ≤ a.1} ∧
      ∀ a, 0 ≤ a.1 → (F a : Ω → ℝ) =ᵐ[P] pt Z a := by
  obtain ⟨F,hF,he⟩ := (s.extension.regular ((freeExtension_uniform _ _ _ _).mpr hz) hw b).L2
  exact ⟨F,hF.continuousOn,fun a ha => by rw [← freeExtension_pt Z e.η ha]; exact he a⟩

theorem MildOn.pair (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hz : UniformMoment P 2 Z) (v : Space d) (ha : 0 ≤ a.1) :
    ShiftPair ξ v (pt Z a) (pt Z (move v a)) := by
  have he := s.extension.equivariant hw b ((freeExtension_uniform _ _ _ _).mpr hz) v a
  rw [freeExtension_pt _ _ ha, freeExtension_pt _ _ (a := move v a) ha] at he
  exact he

theorem MildOn.spatial (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hz : UniformMoment P 2 Z) : SpatialLawOn P Z := by
  intro v n z ht
  exact ShiftPair.joint (ξ := ξ) (v := v) (F := fun i ω => Z (z i,ω))
    (H := fun i ω => Z (move v (z i),ω)) (fun i => s.pair hw b hz v (ht i))

theorem MildOn.stationary (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hz : UniformMoment P 2 Z) (hx : IsColored ξ κ W) :
    PropertyS P Z W ∧ SpatialLawOn P Z ∧ HypothesisA P Z (fun t y => uncentered P Z (t,y)) := by
  refine ⟨?_,s.spatial hw b hz,?_⟩
  · intro v n m z D t ht
    refine ShiftPair.joint (ξ := ξ) (v := v)
      (F := fun i ω => jointSample Z W z D t ω i)
      (H := fun i ω => jointSample Z W (move v ∘ z) (fun i => (D i).plus v) t ω i) ?_
    rintro (i|i)
    · exact s.pair hw b hz v (ht i)
    · exact hx.pair b.meas v (D i) (t i)
  have hs := (jointStationary hw b s.extension ((freeExtension_uniform _ _ _ _).mpr hz) hx).2.2
  filter_upwards [hs,ae_restrict_mem measurableSet_Ioi] with t ht h₀
  have ht' : 0 ≤ t := (mem_Ioi.mp h₀).le
  have he : timeSlice (freeExtension e.η Z) t = timeSlice Z t := by
    funext y ω
    simp [timeSlice,freeExtension,ht']
  simpa only [he,uncentered,freeExtension,ite_eq_left ht'] using ht

end BJ2026
