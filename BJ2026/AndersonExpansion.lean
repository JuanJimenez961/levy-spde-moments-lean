module

public import BJ2026.OrderedProduct
public import BJ2026.OrderedPair
public import BJ2026.WhiteFiltration
public import BJ2026.PhysicalStationarity

/-!
# The symmetric expansion with the spatial integral from Theorem 7.3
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

open scoped RealInnerProductSpace
variable {R : NoiseSet d → ℝ≥0 → Ω → ℝ} {n : ℕ} {x y : Space d} {l θ : ℝ}
  {g : ℝ → Space d → ℝ} {J : Dynamics}

open scoped Classical in
/-- The ordered kernel as written in the manuscript, including the
order-zero convention given by the empty product. -/
def orderedIntegral (g : ℝ → Space d → ℝ) (κ : Space d → ℝ) (η l : ℝ)
    (n : ℕ) (t : ℝ) (x : Space d) (q : MarkTuple d n) : ℝ :=
  if stamp ∘ q ∈ timeSimplex n t then
    η * l^n * (∏ i, (q i).2) *
    ∫ v, ∏ i, g (nextTime (stamp ∘ q) t i - stamp (q i)) (nextSpace v x i - v i) *
      κ ((q i).1.2-v i) ∂tensorMeasure volume n
  else 0

variable [IsSFiniteKernel G]

theorem orderedIntegral_ae (hw : ξ.White) (b : LinearData G κ)
    (hn : ∀ v, 0 ≤ κ v) (hg : ∀ r y, 0 ≤ g r y)
    (hd : DensityOf G (fun r y => ENNReal.ofReal (g r y)))
    (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    ⇑(andersonKernel hw b η l n (t,x)) =ᵐ[tensorMeasure ξ.intensity n]
      orderedIntegral g κ η l n t x :=
  (orderedFn_mem hw b η l n (t,x)).coeFn_toLp.trans
    (orderedFn_integral hw b hn hg hd η l n t x)

theorem orderedIntegral_mem (hw : ξ.White) (b : LinearData G κ)
    (hn : ∀ v, 0 ≤ κ v) (hg : ∀ r y, 0 ≤ g r y)
    (hd : DensityOf G (fun r y => ENNReal.ofReal (g r y)))
    (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    MemLp (orderedIntegral g κ η l n t x) 2 (tensorMeasure ξ.intensity n) :=
  (Lp.memLp _).ae_eq (orderedIntegral_ae hw b hn hg hd η l n t x)

theorem orderedIntegral_toLp (hw : ξ.White) (b : LinearData G κ)
    (hn : ∀ v, 0 ≤ κ v) (hg : ∀ r y, 0 ≤ g r y)
    (hd : DensityOf G (fun r y => ENNReal.ofReal (g r y)))
    (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    (orderedIntegral_mem hw b hn hg hd η l n t x).toLp _ =
      andersonKernel hw b η l n (t,x) := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (orderedIntegral_ae hw b hn hg hd η l n t x).symm

/-- The natural filtration of the white noise suffices. The expansion
starts at one after the free value has been subtracted. -/
theorem MildOn.chaos (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (hr : BasisPaths ξ R) (hf : WhiteFiltration ξ R)
    (b : KernelData G κ) (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r)
    (ht : 0 ≤ t) (x : Space d) :
    ∃ hm : MemLp (pt Z (t,x)) 2 P,
      scalarKernels ξ (hm.toLp _) =
        (fun n => sym (andersonKernel hw b.toLinearData e.η l n (t,x))) ∧
      HasSum (fun n => multiple ξ (n+1)
        (sym (andersonKernel hw b.toLinearData e.η l (n+1) (t,x))))
        (hm.toLp _ - freeVector ξ e.η) := by
  have H := andersonChaos hw ((hr.filtration_iff hw).mp hf) b s.extension
    ((freeExtension_uniform _ _ _ _).mpr hu) hb hl (t,x)
  rw [freeExtension_pt _ _ (a := (t,x)) ht] at H
  obtain ⟨hm,hk,hs,_⟩ := H
  refine ⟨hm,hk,?_⟩
  simpa only [Finset.sum_range_one,zero_multiple] using (hasSum_nat_add_iff' 1).mpr hs

/-- The Green density, the ordered integral, its symmetrization and the
factorial in the isometry belong to a single expansion. -/
theorem FundamentalModel.expansion (B : FundamentalModel G J)
    (hw : ξ.White) (hr : BasisPaths ξ R) (hf : WhiteFiltration ξ R)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (ht : 0 ≤ t) (x : Space d) :
    ∃ g : ℝ → Space d → ℝ, (∀ r y, 0 ≤ g r y) ∧
      DensityOf G (fun r y => ENNReal.ofReal (g r y)) ∧
      ∃ hm : MemLp (pt Z (t,x)) 2 P, ∃ F : Chaos ξ.intensity,
        (∀ n, ⇑(F n) =ᵐ[tensorMeasure ξ.intensity n] orderedIntegral g κ e.η l n t x) ∧
        scalarKernels ξ (hm.toLp _) = (fun n => sym (F n)) ∧
        HasSum (fun n => multiple ξ (n+1) (sym (F (n+1)))) (hm.toLp _ - freeVector ξ e.η) ∧
        ∀ n, ENNReal.ofReal (factorialWeight n * ‖sym (F n)‖^2) =
          ‖e.η‖ₑ^2 * (ξ.variance * ‖l‖ₑ^2)^n * Jterm G h n t := by
  have b := B.hypothesis D
  have k := b.data a₁.a a₂.nonneg a₂.even
  obtain ⟨g,hg,hd⟩ := B.real_density
  obtain ⟨hm,he,hs⟩ := s.chaos hu hw hr hf k hb hl ht x
  exact ⟨g,hg,hd,hm,(fun n => andersonKernel hw k.toLinearData e.η l n (t,x)),
    fun n => orderedIntegral_ae hw k.toLinearData a₂.nonneg hg hd e.η l n t x,he,hs,
    fun n => anderson_factorial hw k.toLinearData a₁.a b.rapid a₂.nonneg e.η l n t x⟩

end BJ2026
