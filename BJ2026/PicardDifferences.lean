module

public import BJ2026.StepRecurrence

/-!
# Joint translation of increments and the recurrence for their exact spatial suprema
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

def increments (X : ℕ → LevyIntegration.Field d Ω) (n : ℕ) := X (n+1) - X n

theorem Equivariant.increment (h : ∀ v, Equivariant ξ v Z) (s t p : ℝ) (v y : Space d) :
    pnorm P p (pt Z (s,v+y) - pt Z (t,y)) =
      pnorm P p (pt Z (s,v) - pt Z (t,0)) := by
  simpa only [pnorm,move,zero_add] using
    (((h y (s,v)).sub (h y (t,0))).law.eLpNorm_eq (ENNReal.ofReal p)).symm

theorem Equivariant.pnorm (h : ∀ v, Equivariant ξ v Z) (s p : ℝ) (y : Space d) :
    BJ2026.pnorm P p (pt Z (s,y)) = BJ2026.pnorm P p (pt Z (s,0)) := by
  simpa only [BJ2026.pnorm,move,zero_add] using
    ((h y (s,0)).law.eLpNorm_eq (ENNReal.ofReal p)).symm

theorem Equivariant.maxMoment (h : ∀ v, Equivariant ξ v Z) (hz : Measurable Z)
    (hp : 0 < p) (s : ℝ) :
    BJ2026.maxMoment P p Z s = BJ2026.pnorm P p (pt Z (s,0)) ^ p := by
  have he (x : Space d) : moment P p (pt Z (s,x)) =
      BJ2026.pnorm P p (pt Z (s,0)) ^ p := by
    rw [← pnorm_pow hp (pt_meas hz _).aemeasurable,Equivariant.pnorm h]
  simp only [BJ2026.maxMoment,he,iSup_const]

theorem Picard.increment_meas (h : Picard ξ G κ e X) (n : ℕ) :
    Measurable (increments X n) :=
  (h.regular _).pred.measurable.sub (h.regular _).pred.measurable

variable [IsSFiniteKernel G]

theorem Picard.increment_shift (h : Picard ξ G κ e X) (hk : Measurable κ) (n : ℕ)
    (v : Space d) : Equivariant ξ v (increments X n) :=
  fun a => (h.equivariant hk v (n+1) a).sub (h.equivariant hk v n a)

theorem Picard.increment_bound (h : Picard ξ G κ e X) (hw : ξ.White)
    (b : KernelData G κ) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hg : LocMoment G κ p) (T : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n (a : ST d), a.1 ≤ T → pnorm P p (pt (increments X n) a) ≤ C := by
  obtain ⟨β,hβ,_,B,hB,hb⟩ := h.local_bound hw b hp hm hg T
  exact ⟨_,ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hB,hB⟩) (expo_fin β (max T 0)),
    fun n _ ha => ((hb (n+1)).sub (hb n) (by linarith)).unweight hβ.le ha⟩

theorem Picard.recurrence (h : Picard ξ G κ e X) (hw : ξ.White)
    (b : KernelData G κ) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hg : LocMoment G κ p) (hK : K ≠ ∞) (hk : ∀ r ∈ Ioc 0 T, mass G r ≤ K)
    (n : ℕ) (ht : t ≤ T) :
    maxMoment P p (increments X (n+1)) t ≤ recurrenceConstant ξ G κ e p T K *
      ∫⁻ s, maxMoment P p (increments X n) s * recurrenceKernel G κ p (t-s) ∂during t := by
  let _ := ξ.isProbability
  have hp' : 0 < p := by linarith
  let M (s : ℝ) := pnorm P p (pt (increments X n) (s,0))
  have hM : Measurable M := (pnorm_meas (P := P) (h.increment_meas n) hp').comp
    (measurable_id.prodMk measurable_const)
  have he := h.increment_shift b.meas n
  obtain ⟨B,hD,hc⟩ := h.increment_bound hw b hp hm hg T
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) : M s ≤ B :=
    hc n (s,0) (hs.2.le.trans ht)
  have hsp (u : ST d) (_ : u.1 ∈ Ioo 0 t) :
      pnorm P p (pt (increments X n) u) ≤ M u.1 := (Equivariant.pnorm he u.1 p u.2).le
  simp_rw [Equivariant.maxMoment he (h.increment_meas n) hp']
  apply iSup_le
  intro x
  rw [← pnorm_pow hp' (pt_meas (h.increment_meas (n+1)) _).aemeasurable]
  exact (h.step (n+1)).recurrence (a := (t,x)) (h.step n) hw b
    (h.regular _) (h.regular _) hp ht hK hk hM hD hbound hsp

end BJ2026
