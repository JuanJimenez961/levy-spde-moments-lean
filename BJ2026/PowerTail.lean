module

public import BJ2026.Layer

/-!
# The power in the crossing argument

Normalize the crossing scale before applying the truncated layer
identity. All constants in this argument depend only on p.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BJ2026.Layer

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Z} {p δ : ℝ}

structure Scale (p δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  cost : let a := ENNReal.ofReal (3*δ^2) * (2:ℝ≥0∞)^p
         a + a ≤ 1

theorem exists_scale (hp : 0 < p) : ∃ δ, Scale p δ := by
  let b := (2:ℝ)^p
  have hb : 1 ≤ b := Real.one_le_rpow (by norm_num) hp.le
  have hb' : 0 < b := by linarith
  let d := 1 / (6*b)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < 6*b)).mpr (by linarith)
  refine ⟨d,hd,hd',?_⟩
  have he : 3*d^2*b + 3*d^2*b ≤ 1 := by
    have hx : 6*d*b = 1 := by unfold d; field_simp
    calc
      _ = (6*d*b) * d := by ring
      _ ≤ _ := by rwa [hx,one_mul]
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_one,
      show ENNReal.ofReal b = (2:ℝ≥0∞)^p by
        rw [show b = _ from rfl, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
          ENNReal.ofReal_ofNat]] at h
  exact h

def cost (p δ : ℝ) := 2 * (ENNReal.ofReal (4/δ))^p

theorem cost_finite (hp : 0 < p) (δ : ℝ) : cost p δ ≠ ∞ :=
  ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)

theorem cost_pos (p : ℝ) (hd : 0 < δ) : 0 < cost p δ :=
  ENNReal.mul_pos (by norm_num) (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
    ENNReal.ofReal_ne_top).ne'

theorem scale_tail (P : Measure Ω) (U : Ω → ℝ≥0∞) {x y c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx : 0 ≤ x) (h : x ≤ c*y) :
    tail P U y ≤ tail P (fun ω => ENNReal.ofReal c ^ p * U ω ^ p) (x^p) := by
  apply measure_mono
  intro ω hω
  change ENNReal.ofReal (x^p) < ENNReal.ofReal c ^ p * U ω ^ p
  rw [← ENNReal.ofReal_rpow_of_nonneg hx hp.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_lt_rpow_iff hp]
  have e := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hc.le] at e
  exact e.trans_lt (ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hc)
    ENNReal.ofReal_ne_top hω)

theorem integrate_power [IsFiniteMeasure P] [SFinite Q]
    {S V : Ω → ℝ≥0∞} {G : Z → ℝ≥0∞} (hp : 0 < p) (hd : Scale p δ)
    (hs : Measurable S) (hv : Measurable V) (hg : Measurable G)
    (ht : ∀ x : ℝ, 0 < x → tail P S (2*x) ≤
      ENNReal.ofReal (3*δ^2) * tail P S x + tail P V (δ*x) + tail Q G (δ*x/2)) :
    (∫⁻ ω, S ω ^ p ∂P) ≤ cost p δ *
      ((∫⁻ ω, V ω ^ p ∂P) + ∫⁻ z, G z ^ p ∂Q) := by
  let c := 4/δ
  have hd' := hd.pos
  have hc : 0 < c := by unfold c; positivity
  have e := of_tails (P := P) (Q := Q)
    (U := fun ω => S ω ^ p) (V := fun ω => ENNReal.ofReal c ^ p * V ω ^ p)
    (G := fun z => ENNReal.ofReal c ^ p * G z ^ p) (hs.pow_const _)
    (measurable_const.mul (hv.pow_const _)) (measurable_const.mul (hg.pow_const _))
    hd.cost (ENNReal.one_le_rpow (by norm_num) hp)
  have ht' : ∀ t : ℝ, 0 < t → tail P (fun ω => S ω ^ p) t ≤
      ENNReal.ofReal (3*δ^2) * tail P (fun ω => (2:ℝ≥0∞)^p * S ω ^ p) t +
      tail P (fun ω => ENNReal.ofReal c ^ p * V ω ^ p) t +
      tail Q (fun z => ENNReal.ofReal c ^ p * G z ^ p) t := by
    intro t hpos
    let x := t ^ p⁻¹ / 2
    have hx : 0 < x := by unfold x; positivity
    have he : (2*x)^p = t := by
      unfold x
      rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_inv_rpow hpos.le hp.ne']
    have h0 : 0 ≤ 2*x := by positivity
    rw [← he]
    have eq : tail P (fun ω => S ω ^ p) ((2*x)^p) = tail P S (2*x) := by
      unfold tail
      simp only [← ENNReal.ofReal_rpow_of_nonneg h0 hp.le, ENNReal.rpow_lt_rpow_iff hp]
    rw [eq]
    apply (ht x hx).trans
    refine add_le_add (add_le_add (mul_le_mul_right ?_ _) ?_) ?_
    · simpa only [ENNReal.ofReal_ofNat] using
        scale_tail P S (y := x) (c := 2) hp (by norm_num) h0 le_rfl
    · apply scale_tail P V hp hc h0
      unfold c
      field_simp
      linarith
    · apply scale_tail Q G hp hc h0
      unfold c
      field_simp
      linarith
  have h := e ht'
  rw [lintegral_const_mul _ (hv.pow_const p), lintegral_const_mul _ (hg.pow_const p),
    ← mul_add, ← mul_assoc] at h
  exact h

end BJ2026.Layer
