module

public import BJ2026.MomentTable

/-!
# Examples 9 through 18. From the deterministic powers to the moment and exponent bounds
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


variable {x : Space d} {h : Space d → ℂ} {l : ℝ} [IsSFiniteKernel G]


variable {A B : ℝ}

def Additive (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (V : LevyIntegration.Field d Ω) := Stochastic ξ G κ (fun _ => 1) V

def maxMoment (P : Measure Ω) (p : ℝ) (V : LevyIntegration.Field d Ω) (t : ℝ) :=
  ⨆ x : Space d, moment P p (pt V (t,x))

theorem additive_exists (hw : ξ.White) (b : KernelData G κ) :
    ∃ V, ξ.Predictable V ∧ Additive ξ G κ V ∧ MeanContinuous P V := by
  let _ := ξ.isProbability
  refine predictable_stochastic hw b (predictable_constant _ _) ?_ ?_
  · exact fun _ _ => ⟨1,ENNReal.one_ne_top,fun _ _ => by
      simp only [pnorm_const zero_lt_two,eNorm_one,le_refl]⟩
  · intro a
    simpa only [pt,sub_self,pnorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ST d => (0 : ℝ≥0∞)) (𝓝 a) (𝓝 0))

theorem Additive.bound (h : Additive ξ G κ V) (hw : ξ.White) (b : LinearData G κ)
    (hp : 2 ≤ p) (t : ℝ) :
    maxMoment P p V t ≤ rosConstant ξ.ν p *
      (kernelMoment G κ 2 t ^ (p/2) + kernelMoment G κ p t) := by
  let _ := ξ.isProbability
  have hp' : 0 < p := by linarith
  have he (q : ℝ) (hq : 0 < q) (a : ST d) :
      weighted (lag G a) κ (fun _ => 1) q = kernelMoment G κ q a.1 := by
    rw [lag_weighted G b.meas b.even hq]
    simp only [ENNReal.one_rpow,one_mul,kernelMoment]
  refine iSup_le (fun x => ?_)
  have H := Stochastic.moment h hw b (predictable_constant _ _) hp (t,x)
    (M := fun _ => 1) measurable_const
    (fun _ _ => by simp [pnorm_const hp'])
    ((he _ zero_lt_two _).trans_ne (b.linear.finite _))
  rwa [he _ zero_lt_two,he p hp'] at H

theorem MomentRow.additive (r : MomentRow G κ p A B) (hw : ξ.White)
    (hk : Measurable κ) (he : Function.Even κ) (h : Additive ξ G κ V)
    (hm : markMoment ξ.ν p ≠ ∞) :
    TwoPowers (maxMoment P p V) A B := by
  obtain ⟨a,rfl,h₂⟩ := r.second
  obtain ⟨C,hC,c⟩ := h₂.integral
  obtain ⟨D,hD,d⟩ := r.power.integral
  exact twoPowers_of_le (H := kernelMoment G κ 2) (J := kernelMoment G κ p)
    (rosConstant_finite hw r.order hm) hC hD (by linarith [r.order])
    (fun t _ => h.bound hw ⟨hk,he,r.linear⟩ r.order t) c d

theorem MomentRow.uniform (r : MomentRow G κ p A B) (hw : ξ.White)
    (hk : Measurable κ) (he : Function.Even κ) (h : Additive ξ G κ V)
    (hm : markMoment ξ.ν p ≠ ∞) : UniformMoment P p V := by
  intro T hT
  have ht := ENNReal.mul_ne_top (rosConstant_finite hw r.order hm)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg
      (show 0 ≤ p/2 by linarith [r.order]) (r.linear T hT),r.power.local T hT⟩)
  refine ne_top_of_le_ne_top ht (iSup_le (fun a => iSup_le (fun ha => ?_)))
  refine (le_iSup (fun x => moment P p (pt V (a.1,x))) a.2).trans
    ((h.bound hw ⟨hk,he,r.linear⟩ r.order a.1).trans (mul_le_mul_right ?_ _))
  have hle : during a.1 ≤ during T := during_mono ha.2
  exact add_le_add (ENNReal.rpow_le_rpow (lintegral_mono' hle le_rfl) (by linarith [r.order]))
    (lintegral_mono' hle le_rfl)

theorem MomentRow.solution (r : MomentRow G κ p A B) (hw : ξ.White)
    (hk : Measurable κ) (he : Function.Even κ) (hg : ∀ T, (∫⁻ t, mass G t ∂during T) ≠ ∞)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hm : markMoment ξ.ν p ≠ ∞) :
    UniformMoment P p Z :=
  solutionMoment hw (r.data hk he hg) s hu r.order hm r.power.local

theorem MomentRow.upper (r : MomentRow G κ p A B) (hw : ξ.White)
    (hk : Measurable κ) (he : Function.Even κ) (hg : ∀ T, (∫⁻ t, mass G t ∂during T) ≠ ∞)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0)
    (hm : markMoment ξ.ν p ≠ ∞) (x : Space d) :
    lyapunov P p Z x ≤ ((p * sInf (admissibleRates ξ.ν G κ e.Lσ p) : ℝ) : EReal) := by
  obtain ⟨_,hβ⟩ := r.rates.admissible
  exact upperExponent hw (r.data hk he hg) s hu hb r.order hm
    (rates_eventually hw hk r.order hm e.Lσ hβ).exists x

end BJ2026
