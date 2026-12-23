import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Strong Spatial Mixing for Proper $q$-Colorings on All Trees at $q \ge \Delta + 1$

This file provides a complete, zero-`sorry`, standard-axiom Lean 4.35.0 formalization
resolving the sharp strong spatial mixing threshold `q_*^{tree}(Δ) = Δ + 1` for proper
`q`-colorings (and list colorings with `|L_v| ≥ deg(v) + 1`) on all finite trees of
maximum degree at most `Δ ≥ 2`.
-/

open scoped BigOperators
open Real Finset

namespace PC1542

/-! ## Section 0: Small Calculus Helpers -/

private lemma hasDerivAt_one_sub (s : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
  convert h using 1; ring

private lemma hasDerivAt_one_add (s : ℝ) : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
  have h := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)
  convert h using 1; ring

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg

private lemma hasDerivAt_exp_two_mul (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * s)) s := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
  have h := (Real.hasDerivAt_exp (2 * s)).comp s hlin
  simpa [Function.comp_def, mul_comm] using h

private lemma nonneg_of_deriv_nonneg_Ici {g gp : ℝ → ℝ} (hg0 : g 0 = 0)
    (hdg : ∀ s, HasDerivAt g (gp s) s) (hgp : ∀ s, 0 ≤ s → 0 ≤ gp s) :
    ∀ s, 0 ≤ s → 0 ≤ g s := by
  have hm : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hdg x).continuousAt.continuousWithinAt)
      (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hdg x).deriv]; exact hgp x (le_of_lt hx))
  intro s hs
  have hle := hm Set.self_mem_Ici hs hs
  linarith

/-! ## Section 1: Linear Algebra Core -/

/-- Exact operator-norm-squared bound for a rank-1 oblique projection `I - u vᵀ` with `⟨u, v⟩ = 1`:
`‖x - ⟨v, x⟩ u‖₂² ≤ ‖u‖₂² ‖v‖₂² ‖x‖₂²`. -/
theorem oblique_proj_norm_sq {q : ℕ} (u v x : Fin q → ℝ)
    (huv : ∑ a : Fin q, u a * v a = 1) :
    ∑ a : Fin q, (x a - u a * (∑ b : Fin q, v b * x b)) ^ 2 ≤
      (∑ a : Fin q, u a ^ 2) * (∑ a : Fin q, v a ^ 2) * (∑ a : Fin q, x a ^ 2) := by
  set U := ∑ a : Fin q, u a ^ 2
  set V := ∑ a : Fin q, v a ^ 2
  set X := ∑ a : Fin q, x a ^ 2
  set α := ∑ a : Fin q, v a * x a
  have hU_nonneg : 0 ≤ U := sum_nonneg fun a _ => sq_nonneg (u a)
  have hV_nonneg : 0 ≤ V := sum_nonneg fun a _ => sq_nonneg (v a)
  have hX_nonneg : 0 ≤ X := sum_nonneg fun a _ => sq_nonneg (x a)
  have hUV_ge : 1 ≤ U * V := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) u v
    rw [huv, one_pow] at hcs
    exact hcs
  have hV_pos : 0 < V := by
    by_contra hle
    have hV0 : V = 0 := le_antisymm (le_of_not_gt hle) hV_nonneg
    rw [hV0, mul_zero] at hUV_ge
    linarith
  let uPerp : Fin q → ℝ := fun a => u a - (1 / V) * v a
  let xPerp : Fin q → ℝ := fun a => x a - (α / V) * v a
  have huPerp_sq : ∑ a : Fin q, uPerp a ^ 2 = U - 1 / V := by
    have h1 : ∀ a : Fin q, uPerp a ^ 2 =
        u a ^ 2 - 2 * (1 / V) * (u a * v a) + (1 / V) ^ 2 * v a ^ 2 := by
      intro a; dsimp only [uPerp]; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    change U - 2 * (1 / V) * (∑ a : Fin q, u a * v a) + (1 / V) ^ 2 * V = U - 1 / V
    rw [huv]
    field_simp [hV_pos.ne']
    ring
  have hxPerp_sq : ∑ a : Fin q, xPerp a ^ 2 = X - α ^ 2 / V := by
    have h1 : ∀ a : Fin q, xPerp a ^ 2 =
        x a ^ 2 - 2 * (α / V) * (v a * x a) + (α / V) ^ 2 * v a ^ 2 := by
      intro a; dsimp only [xPerp]; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    change X - 2 * (α / V) * α + (α / V) ^ 2 * V = X - α ^ 2 / V
    field_simp [hV_pos.ne']
    ring
  have hdiff : ∀ a : Fin q, x a - u a * α = xPerp a - α * uPerp a := by
    intro a; dsimp only [xPerp, uPerp]; field_simp [hV_pos.ne']; ring
  have hnorm_eq : ∑ a : Fin q, (x a - u a * α) ^ 2 =
      (∑ a : Fin q, xPerp a ^ 2) - 2 * α * (∑ a : Fin q, xPerp a * uPerp a) +
      α ^ 2 * (∑ a : Fin q, uPerp a ^ 2) := by
    have h1 : ∀ a : Fin q, (x a - u a * α) ^ 2 =
        xPerp a ^ 2 - 2 * α * (xPerp a * uPerp a) + α ^ 2 * uPerp a ^ 2 := by
      intro a; rw [hdiff a]; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hnorm_eq]
  set A := ∑ a : Fin q, xPerp a ^ 2
  set B := ∑ a : Fin q, uPerp a ^ 2
  set C := ∑ a : Fin q, xPerp a * uPerp a
  have hA_nonneg : 0 ≤ A := sum_nonneg fun a _ => sq_nonneg (xPerp a)
  have hB_nonneg : 0 ≤ B := sum_nonneg fun a _ => sq_nonneg (uPerp a)
  have hC_sq : C ^ 2 ≤ A * B := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) xPerp uPerp
  have h2AB : -2 * α * C ≤ 2 * |α| * Real.sqrt (A * B) := by
    have hC_le : |C| ≤ Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hC_sq
    have h1 : -(α * C) ≤ |α * C| := neg_le_abs (α * C)
    rw [abs_mul] at h1
    have h2 : |α| * |C| ≤ |α| * Real.sqrt (A * B) :=
      mul_le_mul_of_nonneg_left hC_le (abs_nonneg α)
    linarith
  have hstep1 : A - 2 * α * C + α ^ 2 * B ≤ (Real.sqrt A + |α| * Real.sqrt B) ^ 2 := by
    have hsq : (Real.sqrt A + |α| * Real.sqrt B) ^ 2 =
        A + 2 * |α| * Real.sqrt (A * B) + α ^ 2 * B := by
      rw [add_sq, Real.sq_sqrt hA_nonneg, mul_pow, sq_abs, Real.sq_sqrt hB_nonneg,
          Real.sqrt_mul hA_nonneg]
      ring
    linarith
  have hstep2 : (Real.sqrt A + |α| * Real.sqrt B) ^ 2 ≤
      (1 + V * B) * (A + α ^ 2 / V) := by
    have hnonneg : 0 ≤ (Real.sqrt V * Real.sqrt B * Real.sqrt A - |α| / Real.sqrt V) ^ 2 :=
      sq_nonneg _
    have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_nonneg
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nonneg
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nonneg
    have hsqV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
    have hmul : (Real.sqrt V * Real.sqrt B * Real.sqrt A - |α| / Real.sqrt V) ^ 2 =
        V * B * A - 2 * |α| * Real.sqrt A * Real.sqrt B + α ^ 2 / V := by
      field_simp [hsqV_pos.ne']
      have h1 : (Real.sqrt V ^ 2 * Real.sqrt B * Real.sqrt A - |α|) ^ 2 =
          (Real.sqrt V ^ 2) ^ 2 * (Real.sqrt B ^ 2) * (Real.sqrt A ^ 2)
          - 2 * |α| * (Real.sqrt V ^ 2) * Real.sqrt A * Real.sqrt B + |α| ^ 2 := by ring
      rw [h1, hsqV, hsqA, hsqB, sq_abs]
      ring
    have hexp : (Real.sqrt A + |α| * Real.sqrt B) ^ 2 =
        A + 2 * |α| * Real.sqrt A * Real.sqrt B + α ^ 2 * B := by
      rw [add_sq, hsqA, mul_pow, sq_abs, hsqB]; ring
    have hrhs : (1 + V * B) * (A + α ^ 2 / V) =
        A + α ^ 2 / V + V * B * A + α ^ 2 * B := by
      field_simp [hV_pos.ne']; ring
    linarith
  have hident : (1 + V * B) * (A + α ^ 2 / V) = U * V * X := by
    rw [huPerp_sq, hxPerp_sq]
    field_simp [hV_pos.ne']
    ring
  linarith

/-- Kantorovich inequality for finite probability weights `g` and values `X_a ∈ [b, a]`. -/
theorem kantorovich_ineq {q : ℕ} (g X : Fin q → ℝ) (a b : ℝ)
    (hb : 0 < b) (hg_nonneg : ∀ i, 0 ≤ g i) (hg_sum : ∑ i : Fin q, g i = 1)
    (hX_lo : ∀ i, b ≤ X i) (hX_hi : ∀ i, X i ≤ a) :
    (∑ i : Fin q, g i * X i) * (∑ i : Fin q, g i / X i) ≤ (a + b) ^ 2 / (4 * a * b) := by
  have ha : 0 < a := by
    by_cases hq : Nonempty (Fin q)
    · obtain ⟨i⟩ := hq
      linarith [hX_lo i, hX_hi i]
    · have : IsEmpty (Fin q) := not_nonempty_iff.mp hq
      simp at hg_sum
  have hpt : ∀ i : Fin q, g i * X i + a * b * (g i / X i) ≤ (a + b) * g i := by
    intro i
    have hXi : 0 < X i := lt_of_lt_of_le hb (hX_lo i)
    have hprod : 0 ≤ (a - X i) * (X i - b) :=
      mul_nonneg (sub_nonneg.mpr (hX_hi i)) (sub_nonneg.mpr (hX_lo i))
    have h1 : X i + a * b / X i ≤ a + b := by
      have hmul : X i * (X i + a * b / X i) = X i ^ 2 + a * b := by
        field_simp [hXi.ne']
      have hmul_le : X i * (X i + a * b / X i) ≤ X i * (a + b) := by nlinarith
      exact le_of_mul_le_mul_left hmul_le hXi
    have h2 := mul_le_mul_of_nonneg_left h1 (hg_nonneg i)
    have h3 : g i * (X i + a * b / X i) = g i * X i + a * b * (g i / X i) := by ring
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hg_sum, mul_one] at hsum
  set E1 := ∑ i : Fin q, g i * X i
  set E2 := ∑ i : Fin q, g i / X i
  have hE1_nn : 0 ≤ E1 := sum_nonneg fun i _ =>
    mul_nonneg (hg_nonneg i) (le_trans hb.le (hX_lo i))
  have hE2_nn : 0 ≤ E2 := sum_nonneg fun i _ =>
    div_nonneg (hg_nonneg i) (le_trans hb.le (hX_lo i))
  have h4ab : 0 < 4 * a * b := by positivity
  rw [le_div_iff₀ h4ab]
  have hsq1 : (E1 + a * b * E2) ^ 2 ≤ (a + b) ^ 2 := by
    have hnn : 0 ≤ E1 + a * b * E2 := by positivity
    nlinarith
  nlinarith [sq_nonneg (E1 - a * b * E2)]

/-! ## Section 2: Elementary Analytic Inequalities -/

/-- Auxiliary entropy-deficit function `z(c) = (1/c + 1) log(1 + c) - 1`. -/
noncomputable def zDef (c : ℝ) : ℝ := (1 / c + 1) * Real.log (1 + c) - 1

/-- Exact 4-line joint exponential bound: for all `u ≥ 0` and `c ≥ 0`,
`u e^{-u} + c u e^{-2u} ≤ e⁻¹ (1 + c/e + c²/(2e²))`. -/
theorem exp_joint_bound {u c : ℝ} (_hu : 0 ≤ u) (hc : 0 ≤ c) :
    u * Real.exp (-u) + c * u * Real.exp (-2 * u) ≤
      Real.exp (-1) * (1 + c * Real.exp (-1) + c ^ 2 * Real.exp (-2) / 2) := by
  set t := 1 - u
  have hexp_m1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hrew : u * Real.exp (-u) + c * u * Real.exp (-2 * u) =
      Real.exp (-1) * ((1 - t) * Real.exp t + c * Real.exp (-1) * ((1 - t) * Real.exp (2 * t))) := by
    have h1 : Real.exp (-u) = Real.exp (-1) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * u) = Real.exp (-1) * Real.exp (-1) * Real.exp (2 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hu_eq : u = 1 - t := by ring
    rw [h1, h2, hu_eq]; ring
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ hexp_m1_pos.le
  have hc1 : 0 ≤ c * Real.exp (-1) := mul_nonneg hc hexp_m1_pos.le
  have hsq : c ^ 2 * Real.exp (-2) = (c * Real.exp (-1)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  rw [hsq]
  by_cases ht : t ≤ 0
  · have h1 : (1 - t) * Real.exp t ≤ 1 := by
      have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have := mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      exact this
    have h2 : (1 - t) * Real.exp (2 * t) ≤ 1 := by
      have het : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
      have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2t]
      have h1t : 0 ≤ (1 - t) * Real.exp t := mul_nonneg (by linarith) (Real.exp_pos t).le
      nlinarith
    nlinarith [sq_nonneg (c * Real.exp (-1))]
  · push Not at ht
    have h1 : (1 - t) * Real.exp t ≤ 1 - t ^ 2 / 2 := by
      have hge := nonneg_of_deriv_nonneg_Ici
        (g := fun s => 1 - s ^ 2 / 2 - (1 - s) * Real.exp s)
        (gp := fun s => s * (Real.exp s - 1))
        (by simp)
        (fun s => by
          have hA : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-s) s := by
            have := (hasDerivAt_pow 2 s).div_const 2
            convert (hasDerivAt_const s (1 : ℝ)).sub this using 1; ring
          have hB : HasDerivAt (fun x : ℝ => (1 - x) * Real.exp x) (-s * Real.exp s) s := by
            convert (hasDerivAt_one_sub s).mul (Real.hasDerivAt_exp s) using 1; ring
          convert hA.sub hB using 1; ring)
        (fun s hs => mul_nonneg hs (sub_nonneg.mpr (Real.one_le_exp hs)))
        t ht.le
      linarith
    have h2 : (1 - t) * Real.exp (2 * t) ≤ 1 + t := by
      have hgp_nonneg : ∀ s, 0 ≤ s → 0 ≤ 1 - (1 - 2 * s) * Real.exp (2 * s) :=
        nonneg_of_deriv_nonneg_Ici
          (g := fun s => 1 - (1 - 2 * s) * Real.exp (2 * s))
          (gp := fun s => 4 * s * Real.exp (2 * s))
          (by simp)
          (fun s => by
            have h12 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) s := by
              have h2x := (hasDerivAt_id' s).const_mul (2 : ℝ)
              convert (hasDerivAt_const s (1 : ℝ)).sub h2x using 1; ring
            convert (hasDerivAt_const s (1 : ℝ)).sub (h12.mul (hasDerivAt_exp_two_mul s)) using 1
            ring)
          (fun s hs => by positivity)
      have hge := nonneg_of_deriv_nonneg_Ici
        (g := fun s => 1 + s - (1 - s) * Real.exp (2 * s))
        (gp := fun s => 1 - (1 - 2 * s) * Real.exp (2 * s))
        (by simp)
        (fun s => by
          convert (hasDerivAt_one_add s).sub ((hasDerivAt_one_sub s).mul (hasDerivAt_exp_two_mul s)) using 1
          ring)
        hgp_nonneg t ht.le
      linarith
    nlinarith [sq_nonneg (t - c * Real.exp (-1))]

/-- Elementary logarithm bound: for `t ∈ [0, 1)`, `log(1 - t) ≤ -t - t²/2`. -/
theorem log_one_sub_le_neg_sub_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) ≤ -t - t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun s => -s - s ^ 2 / 2 - Real.log (1 - s)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (s ^ 2 / (1 - s)) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have hA : HasDerivAt (fun x : ℝ => -x - x ^ 2 / 2) (-1 - s) s := by
      have hsq := (hasDerivAt_pow 2 s).div_const 2
      convert (hasDerivAt_id' s).neg.sub hsq using 1; ring
    have hB : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := by
      convert (hasDerivAt_one_sub s).log h1s using 1
    convert hA.sub hB using 1
    field_simp [h1s]; ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hderiv s ⟨le_of_lt hs.1, hs.2⟩).deriv]
      have hpos : 0 < 1 - s := by linarith [hs.2]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma hasDerivAt_log_artanh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - x) ^ 2) x := by
    convert (hasDerivAt_one_add x).div (hasDerivAt_one_sub x) h1mx.ne' using 1; ring
  have hpos : (1 + x) / (1 - x) ≠ 0 := (div_pos h1px h1mx).ne'
  convert hq.log hpos using 1
  field_simp [h1mx.ne', h1px.ne', h1mx2.ne']; ring

/-- Sharp rational upper bound for `log(1 + c)` via `u = c / (2 + c)`:
for all `c ≥ 0`, `log(1 + c) ≤ 2 * (u + u³/3 + u⁵/(5*(1 - u²)))`. -/
theorem log_one_add_le_artanh5 {c : ℝ} (hc : 0 ≤ c) :
    let u := c / (2 + c)
    Real.log (1 + c) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  intro u
  have h2c : 0 < 2 + c := by linarith
  have hu0 : 0 ≤ u := div_nonneg hc h2c.le
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one h2c]; linarith
  have hrew : 1 + c = (1 + u) / (1 - u) := by
    dsimp only [u]; field_simp [h2c.ne']; ring
  rw [hrew]
  let f : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / (5 * (1 - x ^ 2))) - Real.log ((1 + x) / (1 - x))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hA1 : HasDerivAt (fun t : ℝ => t + t ^ 3 / 3) (1 + x ^ 2) x := by
      convert (hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3) using 1; ring
    have hA2 : HasDerivAt (fun t : ℝ => t ^ 5 / (5 * (1 - t ^ 2)))
        ((5 * x ^ 4 - 3 * x ^ 6) / (5 * (1 - x ^ 2) ^ 2)) x := by
      have hden : HasDerivAt (fun t : ℝ => 5 * (1 - t ^ 2)) (-10 * x) x := by
        have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
        convert h1.const_mul 5 using 1; ring
      convert (hasDerivAt_pow 5 x).div hden (by positivity) using 1
      field_simp [h1mx2.ne']; ring
    have hA := (hA1.add hA2).const_mul 2
    have hB := hasDerivAt_log_artanh hx.1 hx.2
    convert hA.sub hB using 1
    field_simp [h1mx2.ne']; ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- 7th-order rational upper bound for `log(1 + c)` via `u = c / (2 + c)`. -/
theorem log_one_add_le_artanh7 {c : ℝ} (hc : 0 ≤ c) :
    let u := c / (2 + c)
    Real.log (1 + c) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) := by
  intro u
  have h2c : 0 < 2 + c := by linarith
  have hu0 : 0 ≤ u := div_nonneg hc h2c.le
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one h2c]; linarith
  have hrew : 1 + c = (1 + u) / (1 - u) := by
    dsimp only [u]; field_simp [h2c.ne']; ring
  rw [hrew]
  let f : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2))) - Real.log ((1 + x) / (1 - x))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (4 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hA1 : HasDerivAt (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5) (1 + x ^ 2 + x ^ 4) x := by
      convert ((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5) using 1; ring
    have hA2 : HasDerivAt (fun t : ℝ => t ^ 7 / (7 * (1 - t ^ 2)))
        ((7 * x ^ 6 - 5 * x ^ 8) / (7 * (1 - x ^ 2) ^ 2)) x := by
      have hden : HasDerivAt (fun t : ℝ => 7 * (1 - t ^ 2)) (-14 * x) x := by
        have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
        convert h1.const_mul 7 using 1; ring
      convert (hasDerivAt_pow 7 x).div hden (by positivity) using 1
      field_simp [h1mx2.ne']; ring
    have hA := (hA1.add hA2).const_mul 2
    have hB := hasDerivAt_log_artanh hx.1 hx.2
    convert hA.sub hB using 1
    field_simp [h1mx2.ne']; ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Lower bound for `log(1 + c)` via `u = c / (2 + c)`: `2 * (u + u³/3 + u⁵/5) ≤ log(1 + c)`. -/
theorem artanh5_le_log_one_add {c : ℝ} (hc : 0 ≤ c) :
    let u := c / (2 + c)
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log (1 + c) := by
  intro u
  have h2c : 0 < 2 + c := by linarith
  have hu0 : 0 ≤ u := div_nonneg hc h2c.le
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one h2c]; linarith
  have hrew : 1 + c = (1 + u) / (1 - u) := by
    dsimp only [u]; field_simp [h2c.ne']; ring
  rw [hrew]
  let f : ℝ → ℝ := fun x =>
    Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (2 * x ^ 6 / (1 - x ^ 2)) x := by
    intro x hx
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hB := hasDerivAt_log_artanh hx.1 hx.2
    have hA : HasDerivAt (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5))
        (2 * (1 + x ^ 2 + x ^ 4)) x := by
      convert (((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).const_mul 2 using 1; ring
    convert hB.sub hA using 1
    field_simp [h1mx2.ne']; ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Quadratic upper bound for `exp(-t)` (`t ≥ 0`): `exp(-t) ≤ 1 - t + t²/2`. -/
theorem exp_neg_le_poly2 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h0 : ∀ s, 0 ≤ s → 0 ≤ 1 - Real.exp (-s) := fun s hs =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have h1 : ∀ s, 0 ≤ s → 0 ≤ Real.exp (-s) - (1 - s) :=
    nonneg_of_deriv_nonneg_Ici (by simp)
      (fun s => by convert (hasDerivAt_exp_neg s).sub (hasDerivAt_one_sub s) using 1; ring)
      h0
  have h2 : ∀ s, 0 ≤ s → 0 ≤ 1 - s + s ^ 2 / 2 - Real.exp (-s) :=
    nonneg_of_deriv_nonneg_Ici (by simp)
      (fun s => by
        have hp := (hasDerivAt_one_sub s).add ((hasDerivAt_pow 2 s).div_const 2)
        convert hp.sub (hasDerivAt_exp_neg s) using 1; ring)
      h1
  linarith [h2 t ht]

/-- Alternating degree-4 upper bound for `exp(-t)` (`t ≥ 0`):
`exp(-t) ≤ 1 - t + t²/2 - t³/6 + t⁴/24`. -/
theorem exp_neg_le_poly4 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
  have h2 : ∀ s, 0 ≤ s → 0 ≤ 1 - s + s ^ 2 / 2 - Real.exp (-s) :=
    fun s hs => by linarith [exp_neg_le_poly2 hs]
  have h3 : ∀ s, 0 ≤ s → 0 ≤ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6) :=
    nonneg_of_deriv_nonneg_Ici (by simp)
      (fun s => by
        have hp := ((hasDerivAt_one_sub s).add ((hasDerivAt_pow 2 s).div_const 2)).sub
          ((hasDerivAt_pow 3 s).div_const 6)
        convert (hasDerivAt_exp_neg s).sub hp using 1; ring)
      h2
  have h4 : ∀ s, 0 ≤ s → 0 ≤ 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - Real.exp (-s) :=
    nonneg_of_deriv_nonneg_Ici (by simp)
      (fun s => by
        have hp := (((hasDerivAt_one_sub s).add ((hasDerivAt_pow 2 s).div_const 2)).sub
          ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 4 s).div_const 24)
        convert hp.sub (hasDerivAt_exp_neg s) using 1; ring)
      h3
  linarith [h4 t ht]

/-- Degree-6 rational upper bound for `exp(x)` on `x ∈ [0, 7)`. -/
theorem exp_le_poly6_geom {x : ℝ} (hx0 : 0 ≤ x) (hx7 : x < 7) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / (720 * (1 - x / 7)) := by
  let P : ℝ → ℝ := fun s =>
    1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / (720 * (1 - s / 7))
  let g : ℝ → ℝ := fun s => Real.exp (-s) * P s
  have hg0 : g 0 = 1 := by simp [g, P]
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 7,
      HasDerivAt g (Real.exp (-s) * (s ^ 7 / (35280 * (1 - s / 7) ^ 2))) s := by
    intro s hs
    have h1s : 0 < 1 - s / 7 := by linarith [hs.2]
    have hS : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)
        (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) s := by
      have h1 := hasDerivAt_one_add s
      have h2 := h1.add ((hasDerivAt_pow 2 s).div_const 2)
      have h3 := h2.add ((hasDerivAt_pow 3 s).div_const 6)
      have h4 := h3.add ((hasDerivAt_pow 4 s).div_const 24)
      convert h4.add ((hasDerivAt_pow 5 s).div_const 120) using 1; ring
    have hR : HasDerivAt (fun t : ℝ => t ^ 6 / (720 * (1 - t / 7)))
        ((6 * s ^ 5 * (1 - s / 7) + s ^ 6 / 7) / (720 * (1 - s / 7) ^ 2)) s := by
      have hden : HasDerivAt (fun t : ℝ => 720 * (1 - t / 7)) (-(720 / 7)) s := by
        have hl := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).div_const 7)
        convert hl.const_mul 720 using 1; ring
      convert (hasDerivAt_pow 6 s).div hden (by positivity) using 1
      field_simp [h1s.ne']; ring
    have hP := hS.add hR
    convert (hasDerivAt_exp_neg s).mul hP using 1
    simp only [Pi.add_apply]
    have h7s : 7 - s ≠ 0 := by linarith [hs.2]
    field_simp [h1s.ne', h7s]; ring
  have hmono : MonotoneOn g (Set.Ico 0 7) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 7)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hderiv s ⟨le_of_lt hs.1, hs.2⟩).deriv]
      have h1s : 0 < 1 - s / 7 := by linarith [hs.2]
      have hs0 : 0 ≤ s := le_of_lt hs.1
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx7⟩ hx0
  rw [hg0] at hle
  dsimp only [g, P] at hle
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul := mul_le_mul_of_nonneg_left hle hexp_pos.le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Degree-6 Taylor lower bound for `exp(x)` on `x ≥ 0`. -/
theorem poly6_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Key inequality: for all `c ∈ (0, 1]`, `1 - zDef c ≥ exp(-c / 2)`. -/
theorem one_sub_zDef_ge_exp_neg_half {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Real.exp (-c / 2) ≤ 1 - zDef c := by
  set u := c / (2 + c)
  have h2c : 0 < 2 + c := by linarith
  have hu0 : 0 < u := div_pos hc0 h2c
  have hu3 : u ≤ 1 / 3 := by
    dsimp only [u]; rw [div_le_div_iff₀ h2c (by norm_num : (0 : ℝ) < 3)]; linarith
  have h1mu : 0 < 1 - u := by linarith
  have hc_eq : c = 2 * u / (1 - u) := by
    dsimp only [u]; field_simp [h2c.ne', h1mu.ne']; ring
  have hlog := log_one_add_le_artanh5 hc0.le
  dsimp only at hlog
  have h1c_pos : 0 < 1 / c + 1 := by positivity
  have h1sub : 1 - zDef c ≥ 2 - (1 / c + 1) * (2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2)))) := by
    unfold zDef
    nlinarith [mul_le_mul_of_nonneg_left hlog h1c_pos.le]
  have h1mu2 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
  have h1pu : 0 < 1 + u := by linarith
  have hsimp_lhs : 2 - (1 / c + 1) * (2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2)))) =
      1 - u - u ^ 2 / 3 - u ^ 3 / 3 - u ^ 4 / (5 * (1 - u)) := by
    rw [hc_eq, h1mu2]
    field_simp [hu0.ne', h1mu.ne', h1pu.ne']
    ring
  have hexp : Real.exp (-c / 2) ≤
      1 - (c / 2) + (c / 2) ^ 2 / 2 - (c / 2) ^ 3 / 6 + (c / 2) ^ 4 / 24 := by
    have h := exp_neg_le_poly4 (t := c / 2) (by linarith)
    have hneg : -(c / 2) = -c / 2 := by ring
    rw [hneg] at h; exact h
  have hc2 : c / 2 = u / (1 - u) := by rw [hc_eq]; ring
  rw [hc2] at hexp
  have hpoly : 0 ≤ 20 - 100 * u + 171 * u ^ 2 - 128 * u ^ 3 + 48 * u ^ 4 - 16 * u ^ 5 := by
    have hsq : 0 ≤ 171 * (u - 50 / 171) ^ 2 := by positivity
    have h45 : 0 ≤ 16 * u ^ 4 * (3 - u) := by
      have : 0 ≤ 3 - u := by linarith
      positivity
    have hu3_cube : u ^ 3 ≤ 1 / 27 := by
      have h1 : u ^ 2 ≤ 1 / 9 := by nlinarith
      nlinarith
    nlinarith
  have hdiff : (1 - u - u ^ 2 / 3 - u ^ 3 / 3 - u ^ 4 / (5 * (1 - u))) -
      (1 - u / (1 - u) + (u / (1 - u)) ^ 2 / 2 - (u / (1 - u)) ^ 3 / 6 + (u / (1 - u)) ^ 4 / 24) =
      u ^ 2 * (20 - 100 * u + 171 * u ^ 2 - 128 * u ^ 3 + 48 * u ^ 4 - 16 * u ^ 5) /
        (120 * (1 - u) ^ 4) := by
    field_simp [h1mu.ne']; ring
  have hdiff_nonneg : 0 ≤ (1 - u - u ^ 2 / 3 - u ^ 3 / 3 - u ^ 4 / (5 * (1 - u))) -
      (1 - u / (1 - u) + (u / (1 - u)) ^ 2 / 2 - (u / (1 - u)) ^ 3 / 6 + (u / (1 - u)) ^ 4 / 24) := by
    rw [hdiff]; positivity
  linarith

/-- `zDef` is strictly positive and monotone increasing on `(0, ∞)`. -/
theorem zDef_pos {c : ℝ} (hc : 0 < c) : 0 < zDef c := by
  unfold zDef
  have h := artanh5_le_log_one_add hc.le
  dsimp only at h
  set u := c / (2 + c)
  have h2c : 0 < 2 + c := by linarith
  have hu0 : 0 < u := div_pos hc h2c
  have hgt : 2 * u < Real.log (1 + c) := by
    have : 0 < u ^ 3 / 3 + u ^ 5 / 5 := by positivity
    linarith
  have h1c_pos : 0 < 1 / c + 1 := by positivity
  have hmul := mul_lt_mul_of_pos_left hgt h1c_pos
  have hprod : (1 / c + 1) * (2 * u) = (2 + 2 * c) / (2 + c) := by
    dsimp only [u]; field_simp [hc.ne', h2c.ne']
  rw [hprod] at hmul
  have hge1 : 1 < (2 + 2 * c) / (2 + c) := by rw [one_lt_div h2c]; linarith
  linarith

theorem zDef_mono : MonotoneOn zDef (Set.Ioi 0) := by
  have hderiv : ∀ c ∈ Set.Ioi (0 : ℝ), HasDerivAt zDef ((c - Real.log (1 + c)) / c ^ 2) c := by
    intro c hc
    have hc_pos : 0 < c := Set.mem_Ioi.mp hc
    have h1c : 0 < 1 + c := by linarith
    have hA : HasDerivAt (fun x : ℝ => 1 / x + 1) (-(1 / c ^ 2)) c := by
      have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / c ^ 2)) c := by
        convert (hasDerivAt_const c (1 : ℝ)).div (hasDerivAt_id' c) hc_pos.ne' using 1; ring
      exact (hinv.add (hasDerivAt_const c (1 : ℝ))).congr_deriv (by ring)
    have hB : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + c)) c := by
      convert (hasDerivAt_one_add c).log h1c.ne' using 1
    have hAB := (hA.mul hB).sub (hasDerivAt_const c (1 : ℝ))
    exact hAB.congr_deriv (by field_simp [hc_pos.ne', h1c.ne']; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun c hc => (hderiv c hc).continuousAt.continuousWithinAt
  · exact fun c hc => (hderiv c (interior_subset hc)).differentiableAt.differentiableWithinAt
  · intro c hc
    rw [interior_Ioi] at hc
    rw [(hderiv c hc).deriv]
    have hc_pos : 0 < c := Set.mem_Ioi.mp hc
    have h1c : 0 < 1 + c := by linarith
    have hlog : Real.log (1 + c) ≤ c := by linarith [Real.log_le_sub_one_of_pos h1c]
    have hnum : 0 ≤ c - Real.log (1 + c) := by linarith
    positivity

theorem zDef_one : zDef 1 = 2 * Real.log 2 - 1 := by
  unfold zDef; norm_num

/-- Quantitative bounds on `e = exp 1` and `log 2` proved directly from our elementary lemmas. -/
theorem exp_one_ge : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have h := poly6_le_exp (x := 1) (by norm_num)
  linarith

theorem exp_one_le : Real.exp 1 ≤ (27183 / 10000 : ℝ) := by
  have h := exp_le_poly6_geom (x := 1) (by norm_num) (by norm_num)
  linarith

theorem log_two_ge : (693 / 1000 : ℝ) ≤ Real.log 2 := by
  have h := artanh5_le_log_one_add (c := 1) (by norm_num)
  dsimp only at h
  norm_num at h
  linarith

theorem log_two_le : Real.log 2 ≤ (69316 / 100000 : ℝ) := by
  have h := log_one_add_le_artanh7 (c := 1) (by norm_num)
  dsimp only at h
  norm_num at h
  linarith

theorem zmax_le_99_div_256 : 2 * Real.log 2 - 1 ≤ (99 / 256 : ℝ) := by
  linarith [log_two_le]

/-! ## Section 3: Master Scalar Contraction Theorem -/

/-- Exact factor `H(c)` combining vertex-weight ratio, Kantorovich factor, and joint exponential bound. -/
noncomputable def HDef (c : ℝ) : ℝ :=
  (1 / (1 - zDef c)) *
  (1 + c ^ 2 * (2 + c) ^ 2 / (4 * (1 + c) ^ 2)) *
  (1 + c * Real.exp (-1) + c ^ 2 * Real.exp (-2) / 2)

/-- Exact scalar contraction factor `Φ(d, q, y)` for `d` children, list size `q`, average deficit `y`. -/
noncomputable def PhiDef (d q : ℕ) (y : ℝ) : ℝ :=
  let xi := Real.exp (((d : ℝ) + (d : ℝ) * y) / ((q : ℝ) - 1))
  let c := xi / ((q : ℝ) - 1)
  ((d : ℝ) * (1 - y) / (q : ℝ)) * (xi * Real.exp (-1)) * HDef c

/-- Exponential upper bound on `HDef c` for `c ∈ (0, 1]`. -/
theorem HDef_le_exp {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    HDef c ≤ Real.exp ((1 / 2 + Real.exp (-1)) * c + c ^ 2) := by
  unfold HDef
  have hz1 : 0 < 1 - zDef c := by
    have := one_sub_zDef_ge_exp_neg_half hc0 hc1
    linarith [Real.exp_pos (-c / 2)]
  have h1 : 1 / (1 - zDef c) ≤ Real.exp (c / 2) := by
    rw [div_le_iff₀ hz1]
    have hge := one_sub_zDef_ge_exp_neg_half hc0 hc1
    have hmul := mul_le_mul_of_nonneg_left hge (Real.exp_pos (c / 2)).le
    have h1eq : Real.exp (c / 2) * Real.exp (-c / 2) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    linarith
  have h2 : 1 + c ^ 2 * (2 + c) ^ 2 / (4 * (1 + c) ^ 2) ≤ Real.exp (c ^ 2) := by
    have hfrac : (2 + c) ^ 2 / (4 * (1 + c) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hpoly : 1 + c ^ 2 * (2 + c) ^ 2 / (4 * (1 + c) ^ 2) ≤ 1 + c ^ 2 := by
      have : c ^ 2 * (2 + c) ^ 2 / (4 * (1 + c) ^ 2) = c ^ 2 * ((2 + c) ^ 2 / (4 * (1 + c) ^ 2)) := by ring
      rw [this]; nlinarith [sq_nonneg c]
    linarith [Real.add_one_le_exp (c ^ 2)]
  have h3 : 1 + c * Real.exp (-1) + c ^ 2 * Real.exp (-2) / 2 ≤ Real.exp (c * Real.exp (-1)) := by
    set x := c * Real.exp (-1)
    have hx : 0 ≤ x := by positivity
    have hsq : c ^ 2 * Real.exp (-2) = x ^ 2 := by
      dsimp only [x]; rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [hsq]
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hp2 : 0 ≤ 1 + c ^ 2 * (2 + c) ^ 2 / (4 * (1 + c) ^ 2) := by positivity
  have hp3 : 0 ≤ 1 + c * Real.exp (-1) + c ^ 2 * Real.exp (-2) / 2 := by positivity
  have hprod12 : (1 / (1 - zDef c)) * (1 + c ^ 2 * (2 + c) ^ 2 / (4 * (1 + c) ^ 2)) ≤
      Real.exp (c / 2) * Real.exp (c ^ 2) :=
    mul_le_mul h1 h2 hp2 (Real.exp_pos _).le
  have hprod123 := mul_le_mul hprod12 h3 hp3 (by positivity)
  have hexp_eq : Real.exp (c / 2) * Real.exp (c ^ 2) * Real.exp (c * Real.exp (-1)) =
      Real.exp ((1 / 2 + Real.exp (-1)) * c + c ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linarith

/-- Monotonicity of `HDef` on `(0, c2]` whenever `zDef c2 < 1`. -/
theorem HDef_mono {c1 c2 : ℝ} (hc1 : 0 < c1) (hle : c1 ≤ c2) (hc2 : zDef c2 < 1) :
    HDef c1 ≤ HDef c2 := by
  unfold HDef
  have hc2_pos : 0 < c2 := lt_of_lt_of_le hc1 hle
  have hz_le : zDef c1 ≤ zDef c2 := zDef_mono hc1 hc2_pos hle
  have h1_pos : 0 < 1 - zDef c2 := by linarith
  have h1_le : 1 / (1 - zDef c1) ≤ 1 / (1 - zDef c2) :=
    one_div_le_one_div_of_le h1_pos (by linarith)
  have h2_le : 1 + c1 ^ 2 * (2 + c1) ^ 2 / (4 * (1 + c1) ^ 2) ≤
      1 + c2 ^ 2 * (2 + c2) ^ 2 / (4 * (1 + c2) ^ 2) := by
    have hbase : c1 * (2 + c1) / (1 + c1) ≤ c2 * (2 + c2) / (1 + c2) := by
      have h1 : c1 * (2 + c1) / (1 + c1) = c1 + 1 - 1 / (1 + c1) := by
        field_simp [(by linarith : (1 + c1) ≠ 0)]; ring
      have h2 : c2 * (2 + c2) / (1 + c2) = c2 + 1 - 1 / (1 + c2) := by
        field_simp [(by linarith : (1 + c2) ≠ 0)]; ring
      rw [h1, h2]
      have hinv : 1 / (1 + c2) ≤ 1 / (1 + c1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hnn1 : 0 ≤ c1 * (2 + c1) / (1 + c1) := by positivity
    have hsq : (c1 * (2 + c1) / (1 + c1)) ^ 2 ≤ (c2 * (2 + c2) / (1 + c2)) ^ 2 := by nlinarith
    have heq1 : c1 ^ 2 * (2 + c1) ^ 2 / (4 * (1 + c1) ^ 2) =
        (c1 * (2 + c1) / (1 + c1)) ^ 2 / 4 := by
      field_simp [(by linarith : (1 + c1) ≠ 0)]
    have heq2 : c2 ^ 2 * (2 + c2) ^ 2 / (4 * (1 + c2) ^ 2) =
        (c2 * (2 + c2) / (1 + c2)) ^ 2 / 4 := by
      field_simp [(by linarith : (1 + c2) ≠ 0)]
    rw [heq1, heq2]; linarith
  have h3_le : 1 + c1 * Real.exp (-1) + c1 ^ 2 * Real.exp (-2) / 2 ≤
      1 + c2 * Real.exp (-1) + c2 ^ 2 * Real.exp (-2) / 2 := by
    have hsq : c1 ^ 2 ≤ c2 ^ 2 := by nlinarith
    have he1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have he2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
    nlinarith
  have hp2 : 0 ≤ 1 + c1 ^ 2 * (2 + c1) ^ 2 / (4 * (1 + c1) ^ 2) := by positivity
  have hp3 : 0 ≤ 1 + c1 * Real.exp (-1) + c1 ^ 2 * Real.exp (-2) / 2 := by positivity
  have h12 : (1 / (1 - zDef c1)) * (1 + c1 ^ 2 * (2 + c1) ^ 2 / (4 * (1 + c1) ^ 2)) ≤
      (1 / (1 - zDef c2)) * (1 + c2 ^ 2 * (2 + c2) ^ 2 / (4 * (1 + c2) ^ 2)) :=
    mul_le_mul h1_le h2_le hp2 (by positivity)
  exact mul_le_mul h12 h3_le hp3 (by positivity)

/-- `G(d, y) = (1 - y) exp(d y / (d + 1))` is strictly decreasing on `[0, 1)`. -/
theorem G_antitone (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (1 - b) * Real.exp ((d : ℝ) * b / ((d : ℝ) + 1)) ≤
    (1 - a) * Real.exp ((d : ℝ) * a / ((d : ℝ) + 1)) := by
  let f : ℝ → ℝ := fun y => (1 - y) * Real.exp ((d : ℝ) * y / ((d : ℝ) + 1))
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hderiv : ∀ y, HasDerivAt f
      (-((1 + (d : ℝ) * y) / ((d : ℝ) + 1)) * Real.exp ((d : ℝ) * y / ((d : ℝ) + 1))) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ => (d : ℝ) * t / ((d : ℝ) + 1))
        ((d : ℝ) / ((d : ℝ) + 1)) y := by
      have := ((hasDerivAt_id' y).const_mul (d : ℝ)).div_const ((d : ℝ) + 1)
      convert this using 1; ring
    have he : HasDerivAt (fun t : ℝ => Real.exp ((d : ℝ) * t / ((d : ℝ) + 1)))
        (Real.exp ((d : ℝ) * y / ((d : ℝ) + 1)) * ((d : ℝ) / ((d : ℝ) + 1))) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp y hlin
    exact ((hasDerivAt_one_sub y).mul he).congr_deriv (by field_simp [hd1.ne']; ring)
  have hanti : AntitoneOn f (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      rw [(hderiv y).deriv]
      have h1dy : 0 ≤ 1 + (d : ℝ) * y := by
        have : 0 ≤ (d : ℝ) * y := mul_nonneg (Nat.cast_nonneg d) (le_of_lt hy.1)
        linarith
      have hpos : 0 ≤ (1 + (d : ℝ) * y) / ((d : ℝ) + 1) * Real.exp ((d : ℝ) * y / ((d : ℝ) + 1)) := by
        positivity
      linarith
  exact hanti ⟨ha, lt_of_le_of_lt hab hb⟩ ⟨le_trans ha hab, hb⟩ hab

/-- Analytic proof of `PhiDef d (d + 2) y ≤ 1 - 1 / (10 * (d + 2))` for ALL `d ≥ 36`! -/
theorem master_scalar_tail {d : ℕ} (hd : 36 ≤ d) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 2 * Real.log 2 - 1) :
    PhiDef d (d + 2) y ≤ 1 - 1 / (10 * ((d + 2 : ℕ) : ℝ)) := by
  set q : ℝ := ((d + 2 : ℕ) : ℝ)
  have hq_eq : q = (d : ℝ) + 2 := by push_cast [q]; ring
  have hq_ge : 38 ≤ q := by
    have : (36 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hd_eq : (d : ℝ) = q - 2 := by linarith
  have hy_lt1 : y < 1 := by linarith [zmax_le_99_div_256]
  set xi := Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1))
  set c := xi / (q - 1)
  have hxi_pos : 0 < xi := Real.exp_pos _
  have hc_pos : 0 < c := div_pos hxi_pos hqm1_pos
  have hxi_le_exp : xi ≤ Real.exp (1 + y) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hqm1_pos]
    nlinarith
  have hexp2l2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring]
    rw [Real.exp_log (by norm_num)]; norm_num
  have hxi_le_4 : xi ≤ 4 :=
    le_trans hxi_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hexp2l2.le)
  have hc_le_1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one hqm1_pos]; linarith
  set zmax := 2 * Real.log 2 - 1
  have hzmax_pos : 0 < zmax := by linarith [log_two_ge]
  have hchord : Real.exp (1 + y) ≤ Real.exp 1 + ((4 - Real.exp 1) / zmax) * y := by
    have hconv : ConvexOn ℝ (Set.Icc (1 : ℝ) (2 * Real.log 2)) Real.exp :=
      convexOn_exp.subset (Set.subset_univ _) (convex_Icc _ _)
    set t := y / zmax
    have ht0 : 0 ≤ t := div_nonneg hy0 hzmax_pos.le
    have ht1 : t ≤ 1 := (div_le_one hzmax_pos).mpr hy1
    have h1y : 1 + y = (1 - t) * 1 + t * (2 * Real.log 2) := by
      have hz_ne : 2 * Real.log 2 - 1 ≠ 0 := hzmax_pos.ne'
      dsimp only [t, zmax]; field_simp [hz_ne]; ring
    have hmem1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) (2 * Real.log 2) := ⟨le_rfl, by linarith [hzmax_pos]⟩
    have hmem2 : 2 * Real.log 2 ∈ Set.Icc (1 : ℝ) (2 * Real.log 2) := ⟨by linarith [hzmax_pos], le_rfl⟩
    have hineq := hconv.2 hmem1 hmem2 (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul] at hineq
    rw [← h1y, hexp2l2] at hineq
    have hrew : (1 - t) * Real.exp 1 + t * 4 = Real.exp 1 + ((4 - Real.exp 1) / zmax) * y := by
      dsimp only [t]; field_simp [hzmax_pos.ne']; ring
    linarith
  have ha1_xi : (1 / 2 + Real.exp (-1)) * xi ≤ 236 / 100 + 289 / 100 * y := by
    have he_inv : Real.exp (-1) ≤ 1000 / 2718 := by
      rw [Real.exp_neg, ← one_div]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2718 / 1000) exp_one_ge]
    have he1_le : Real.exp 1 ≤ 27183 / 10000 := exp_one_le
    have he1_ge : 2718 / 1000 ≤ Real.exp 1 := exp_one_ge
    have hz_ge : 386 / 1000 ≤ zmax := by dsimp only [zmax]; linarith [log_two_ge]
    have hprod0 : (1 / 2 + Real.exp (-1)) * Real.exp 1 ≤ 236 / 100 := by
      have h1 : (1 / 2 + Real.exp (-1)) * Real.exp 1 = Real.exp 1 / 2 + 1 := by
        rw [add_mul, ← Real.exp_add]; norm_num; ring
      rw [h1]; linarith
    have hslope : (1 / 2 + Real.exp (-1)) * ((4 - Real.exp 1) / zmax) ≤ 289 / 100 := by
      have h1 : 1 / 2 + Real.exp (-1) ≤ 1 / 2 + 1000 / 2718 := by linarith
      have h2 : 4 - Real.exp 1 ≤ 4 - 2718 / 1000 := by linarith
      have h3 : (4 - Real.exp 1) / zmax ≤ (4 - 2718 / 1000) / (386 / 1000) :=
        div_le_div₀ (by norm_num) h2 (by norm_num) hz_ge
      have h4 : 0 ≤ 1 / 2 + Real.exp (-1) := by positivity
      have h5 : 0 ≤ (4 - Real.exp 1) / zmax := div_nonneg (by linarith) hzmax_pos.le
      nlinarith
    have hstep := mul_le_mul_of_nonneg_left (le_trans hxi_le_exp hchord)
      (by positivity : 0 ≤ 1 / 2 + Real.exp (-1))
    rw [mul_add, ← mul_assoc] at hstep
    nlinarith
  have hPhi_le : PhiDef d (d + 2) y ≤ Real.exp (-1 / (9 * q)) := by
    unfold PhiDef
    have hH := HDef_le_exp hc_pos hc_le_1
    have h1my_nn : 0 ≤ 1 - y := by linarith
    have h1 : (d : ℝ) * (1 - y) / q * (xi * Real.exp (-1)) * HDef c ≤
        ((d : ℝ) / q) * (1 - y) * (xi * Real.exp (-1)) * Real.exp ((1 / 2 + Real.exp (-1)) * c + c ^ 2) := by
      have hrew : (d : ℝ) * (1 - y) / q = ((d : ℝ) / q) * (1 - y) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
    have hdq_le : (d : ℝ) / q ≤ Real.exp (-2 / q - 2 / q ^ 2) := by
      have hpos : 0 < (d : ℝ) / q := by positivity
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.mpr
      have hrew : (d : ℝ) / q = 1 - 2 / q := by rw [hd_eq]; field_simp [hq_pos.ne']
      rw [hrew]
      have hlog := log_one_sub_le_neg_sub_sq (t := 2 / q) (by positivity) (by rw [div_lt_one hq_pos]; linarith)
      have hsq : (2 / q) ^ 2 / 2 = 2 / q ^ 2 := by ring
      have hneg : -(2 / q) = -2 / q := by ring
      linarith
    have h1my_le : 1 - y ≤ Real.exp (-y - y ^ 2 / 2) := by
      have hpos : 0 < 1 - y := by linarith
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (log_one_sub_le_neg_sub_sq hy0 hy_lt1)
    have hprod_le : ((d : ℝ) / q) * (1 - y) ≤ Real.exp (-2 / q - 2 / q ^ 2 + (-y - y ^ 2 / 2)) := by
      rw [Real.exp_add]
      exact mul_le_mul hdq_le h1my_le h1my_nn (Real.exp_pos _).le
    have hxi_e : xi * Real.exp (-1) = Real.exp (((d : ℝ) * y - 1) / (q - 1)) := by
      dsimp only [xi]
      rw [← Real.exp_add]
      congr 1
      rw [hd_eq]; field_simp [hqm1_pos.ne']; ring
    have htotal : ((d : ℝ) / q) * (1 - y) * (xi * Real.exp (-1)) *
        Real.exp ((1 / 2 + Real.exp (-1)) * c + c ^ 2) ≤
        Real.exp ((-2 / q - 2 / q ^ 2 - y - y ^ 2 / 2) +
          ((d : ℝ) * y - 1) / (q - 1) + ((1 / 2 + Real.exp (-1)) * c + c ^ 2)) := by
      rw [hxi_e]
      have hstep := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos (((d : ℝ) * y - 1) / (q - 1))).le
      have hstep2 := mul_le_mul_of_nonneg_right hstep (Real.exp_pos ((1 / 2 + Real.exp (-1)) * c + c ^ 2)).le
      have hrhs : Real.exp (-2 / q - 2 / q ^ 2 + (-y - y ^ 2 / 2)) *
          Real.exp (((d : ℝ) * y - 1) / (q - 1)) *
          Real.exp ((1 / 2 + Real.exp (-1)) * c + c ^ 2) =
          Real.exp ((-2 / q - 2 / q ^ 2 - y - y ^ 2 / 2) +
            ((d : ℝ) * y - 1) / (q - 1) + ((1 / 2 + Real.exp (-1)) * c + c ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    have hexp_bound : (-2 / q - 2 / q ^ 2 - y - y ^ 2 / 2) +
        ((d : ℝ) * y - 1) / (q - 1) + ((1 / 2 + Real.exp (-1)) * c + c ^ 2) ≤ -1 / (9 * q) := by
      have hc1_ub : (1 / 2 + Real.exp (-1)) * c ≤ (236 / 100 + 289 / 100 * y) / (q - 1) := by
        dsimp only [c]; rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right ha1_xi hqm1_pos.le
      have hc2_ub : c ^ 2 ≤ 16 / (q - 1) ^ 2 := by
        dsimp only [c]; rw [div_pow]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hdy : ((d : ℝ) * y - 1) / (q - 1) - y = -(y + 1) / (q - 1) := by
        rw [hd_eq]; field_simp [hqm1_pos.ne']; ring
      have hquad : (189 / 100 / (q - 1)) * y - y ^ 2 / 2 ≤ 18 / 10 / (q - 1) ^ 2 := by
        have hsq : 0 ≤ (y - 189 / 100 / (q - 1)) ^ 2 / 2 := by positivity
        have h1 : (189 / 100 / (q - 1)) ^ 2 / 2 ≤ 18 / 10 / (q - 1) ^ 2 := by
          have hrew : (189 / 100 / (q - 1)) ^ 2 / 2 = ((189 / 100 : ℝ) ^ 2 / 2) / (q - 1) ^ 2 := by
            field_simp [hqm1_pos.ne']
          rw [hrew]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        nlinarith
      have hpoly_q : -2 / q - 2 / q ^ 2 + 136 / 100 / (q - 1) + 178 / 10 / (q - 1) ^ 2 ≤ -1 / (9 * q) := by
        have hdenom : 0 < 900 * q ^ 2 * (q - 1) ^ 2 := by positivity
        rw [← sub_nonneg]
        have hrew : -1 / (9 * q) - (-2 / q - 2 / q ^ 2 + 136 / 100 / (q - 1) + 178 / 10 / (q - 1) ^ 2) =
            (476 * q ^ 3 - 16396 * q ^ 2 - 1900 * q + 1800) / (900 * q ^ 2 * (q - 1) ^ 2) := by
          field_simp [hq_pos.ne', hqm1_pos.ne']; ring
        rw [hrew]
        apply div_nonneg _ hdenom.le
        -- Shift q = 38 + s (s ≥ 0): 476 q³ - 16396 q² - 1900 q + 1800 = 2372848 + 814036 s + 37868 s² + 476 s³ ≥ 0!
        have hshift : 476 * q ^ 3 - 16396 * q ^ 2 - 1900 * q + 1800 =
            2372848 + 814036 * (q - 38) + 37868 * (q - 38) ^ 2 + 476 * (q - 38) ^ 3 := by ring
        rw [hshift]
        have hq38 : 0 ≤ q - 38 := by linarith
        positivity
      have hcomb : (-2 / q - 2 / q ^ 2 - y - y ^ 2 / 2) +
          ((d : ℝ) * y - 1) / (q - 1) + ((236 / 100 + 289 / 100 * y) / (q - 1) + 16 / (q - 1) ^ 2) =
          (-2 / q - 2 / q ^ 2 + 136 / 100 / (q - 1) + 16 / (q - 1) ^ 2) +
          ((189 / 100 / (q - 1)) * y - y ^ 2 / 2) := by
        have h1 : ((d : ℝ) * y - 1) / (q - 1) - y = -(y + 1) / (q - 1) := hdy
        linarith [show -(y + 1) / (q - 1) + (236 / 100 + 289 / 100 * y) / (q - 1) =
            136 / 100 / (q - 1) + (189 / 100 / (q - 1)) * y by ring]
      have h178 : 16 / (q - 1) ^ 2 + 18 / 10 / (q - 1) ^ 2 = 178 / 10 / (q - 1) ^ 2 := by ring
      linarith
    exact le_trans h1 (le_trans htotal (Real.exp_le_exp.mpr hexp_bound))
  have hexp_to_lin : Real.exp (-1 / (9 * q)) ≤ 1 - 1 / (10 * q) := by
    have h := exp_neg_le_poly2 (t := 1 / (9 * q)) (by positivity)
    have hneg : -(1 / (9 * q)) = -1 / (9 * q) := by ring
    rw [hneg] at h
    have hdiff : (1 - 1 / (10 * q)) - (1 - 1 / (9 * q) + (1 / (9 * q)) ^ 2 / 2) =
        (9 * q - 5) / (810 * q ^ 2) := by
      field_simp [hq_pos.ne']; ring
    have hnn : 0 ≤ (9 * q - 5) / (810 * q ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  exact le_trans hPhi_le hexp_to_lin

/-! ### Finite Range `1 ≤ d ≤ 35`: Pure-`Nat` Fixed-Point Certification (`decide`, Zero Extra Axioms!) -/

/-- Fixed-point scale `S = 10^6` for pure-`Nat` kernel evaluation. -/
def SScale : ℕ := 1000000

/-- Ceiling division of natural numbers: `a / b ≤ cdivNat a b`. -/
def cdivNat (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma div_le_cdivNat {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ cdivNat a b * b := by
    unfold cdivNat
    have hmod := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at hmod
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast hnat

private lemma floor_div_le {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hnat : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast hnat

/-- Pure-`Nat` fixed-point upper bound for `exp(nx / S)` (`0 ≤ nx < 7 * S`). -/
def expPosUbNat (nx : ℕ) : ℕ :=
  let S := SScale
  let x1 := nx
  let x2 := cdivNat (x1 * nx) S
  let x3 := cdivNat (x2 * nx) S
  let x4 := cdivNat (x3 * nx) S
  let x5 := cdivNat (x4 * nx) S
  let x6 := cdivNat (x5 * nx) S
  let rem := cdivNat (7 * x6 * S) (720 * (7 * S - nx))
  S + x1 + cdivNat x2 2 + cdivNat x3 6 + cdivNat x4 24 + cdivNat x5 120 + rem

private lemma exp_le_expPosUbNat {x : ℝ} {nx : ℕ} (_hx0 : 0 ≤ x)
    (hx_le : x ≤ (nx : ℝ) / (SScale : ℝ)) (hnx7 : nx < 7 * SScale) :
    Real.exp x ≤ (expPosUbNat nx : ℝ) / (SScale : ℝ) := by
  set S : ℝ := (SScale : ℝ)
  have hS_pos : 0 < S := by norm_num [S, SScale]
  have hS_nat : 0 < SScale := by norm_num [SScale]
  set r : ℝ := (nx : ℝ) / S
  have hr0 : 0 ≤ r := by positivity
  have hr7 : r < 7 := by
    dsimp only [r]; rw [div_lt_iff₀ hS_pos]
    have : (nx : ℝ) < 7 * S := by dsimp only [S]; exact_mod_cast hnx7
    linarith
  have hstep1 : Real.exp x ≤ Real.exp r := Real.exp_le_exp.mpr hx_le
  have hstep2 := exp_le_poly6_geom hr0 hr7
  -- Bound r^k ≤ x_k / S inductively!
  set x1 := nx
  set x2 := cdivNat (x1 * nx) SScale
  set x3 := cdivNat (x2 * nx) SScale
  set x4 := cdivNat (x3 * nx) SScale
  set x5 := cdivNat (x4 * nx) SScale
  set x6 := cdivNat (x5 * nx) SScale
  have hx1 : r ^ 1 ≤ (x1 : ℝ) / S := by simp [x1, r]
  have hpow_step : ∀ {k : ℕ} {a : ℕ}, r ^ k ≤ (a : ℝ) / S →
      r ^ (k + 1) ≤ (cdivNat (a * nx) SScale : ℝ) / S := by
    intro k a ha
    rw [pow_succ]
    have hmul : r ^ k * r ≤ ((a : ℝ) / S) * ((nx : ℝ) / S) :=
      mul_le_mul ha le_rfl hr0 (by positivity)
    have hcd := div_le_cdivNat (a := a * nx) hS_nat
    have hrew : ((a : ℝ) / S) * ((nx : ℝ) / S) = ((a * nx : ℕ) : ℝ) / S / S := by
      push_cast; ring
    rw [hrew] at hmul
    exact le_trans hmul (div_le_div_of_nonneg_right hcd hS_pos.le)
  have hx2 : r ^ 2 ≤ (x2 : ℝ) / S := hpow_step hx1
  have hx3 : r ^ 3 ≤ (x3 : ℝ) / S := hpow_step hx2
  have hx4 : r ^ 4 ≤ (x4 : ℝ) / S := hpow_step hx3
  have hx5 : r ^ 5 ≤ (x5 : ℝ) / S := hpow_step hx4
  have hx6 : r ^ 6 ≤ (x6 : ℝ) / S := hpow_step hx5
  have hdiv_step : ∀ {m : ℕ} {v : ℝ} {a : ℕ}, 0 < m → v ≤ (a : ℝ) / S →
      v / (m : ℝ) ≤ (cdivNat a m : ℝ) / S := by
    intro m v a hm hv
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h1 : v / (m : ℝ) ≤ ((a : ℝ) / (m : ℝ)) / S := by
      have : ((a : ℝ) / S) / (m : ℝ) = ((a : ℝ) / (m : ℝ)) / S := by ring
      rw [← this]; exact div_le_div_of_nonneg_right hv hmR.le
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat hm) hS_pos.le)
  have ht2 : r ^ 2 / 2 ≤ (cdivNat x2 2 : ℝ) / S := by simpa using hdiv_step (m := 2) (by norm_num) hx2
  have ht3 : r ^ 3 / 6 ≤ (cdivNat x3 6 : ℝ) / S := by simpa using hdiv_step (m := 6) (by norm_num) hx3
  have ht4 : r ^ 4 / 24 ≤ (cdivNat x4 24 : ℝ) / S := by simpa using hdiv_step (m := 24) (by norm_num) hx4
  have ht5 : r ^ 5 / 120 ≤ (cdivNat x5 120 : ℝ) / S := by simpa using hdiv_step (m := 120) (by norm_num) hx5
  have hrem : r ^ 6 / (720 * (1 - r / 7)) ≤
      (cdivNat (7 * x6 * SScale) (720 * (7 * SScale - nx)) : ℝ) / S := by
    have hden_nat : 0 < 720 * (7 * SScale - nx) := by omega
    have h1mr : 1 - r / 7 = ((7 * SScale - nx : ℕ) : ℝ) / (7 * S) := by
      dsimp only [r, x1]
      rw [Nat.cast_sub (le_of_lt hnx7)]; push_cast [S, x1]; field_simp [hS_pos.ne']
    have h1mr_pos : 0 < 1 - r / 7 := by linarith
    have h1 : r ^ 6 / (720 * (1 - r / 7)) ≤ ((x6 : ℝ) / S) / (720 * (1 - r / 7)) :=
      div_le_div_of_nonneg_right hx6 (by positivity)
    have h2 : ((x6 : ℝ) / S) / (720 * (1 - r / 7)) =
        (((7 * x6 * SScale : ℕ) : ℝ) / ((720 * (7 * SScale - nx) : ℕ) : ℝ)) / S := by
      rw [h1mr]
      have hne : ((7 * SScale - nx : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 7 * SScale - nx ≠ 0)
      push_cast [S]; field_simp [hS_pos.ne', hne]
    rw [h2] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat hden_nat) hS_pos.le)
  have hsum : (expPosUbNat nx : ℝ) / S =
      1 + (x1 : ℝ) / S + (cdivNat x2 2 : ℝ) / S + (cdivNat x3 6 : ℝ) / S +
      (cdivNat x4 24 : ℝ) / S + (cdivNat x5 120 : ℝ) / S +
      (cdivNat (7 * x6 * SScale) (720 * (7 * SScale - nx)) : ℝ) / S := by
    unfold expPosUbNat; push_cast [S, x1, x2, x3, x4, x5, x6]
    field_simp [hS_pos.ne']
  rw [hsum]
  linarith

/-- Pure-`Nat` fixed-point upper bound for `exp(-t)` given `nt_lo / S ≤ t ≤ 1`. -/
def expNegUbNat (ntLo : ℕ) : ℕ :=
  let S := SScale
  let t2 := cdivNat (ntLo * ntLo) S
  let t3Lo := (ntLo * ntLo * ntLo) / (S * S)
  let t4 := cdivNat (t2 * t2) S
  S - ntLo + cdivNat t2 2 - t3Lo / 6 + cdivNat t4 24

private lemma exp_neg_le_expNegUbNat {t : ℝ} {ntLo : ℕ}
    (ht_ge : (ntLo : ℝ) / (SScale : ℝ) ≤ t) (hnt_le : ntLo ≤ SScale) :
    Real.exp (-t) ≤ (expNegUbNat ntLo : ℝ) / (SScale : ℝ) := by
  set S : ℝ := (SScale : ℝ)
  have hS_pos : 0 < S := by norm_num [S, SScale]
  have hS_nat : 0 < SScale := by norm_num [SScale]
  set r : ℝ := (ntLo : ℝ) / S
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one hS_pos]; dsimp only [S]; exact_mod_cast hnt_le
  have hstep1 : Real.exp (-t) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
  have hstep2 := exp_neg_le_poly4 hr0
  set t2 := cdivNat (ntLo * ntLo) SScale
  set t3Lo := (ntLo * ntLo * ntLo) / (SScale * SScale)
  set t4 := cdivNat (t2 * t2) SScale
  have ht2 : r ^ 2 ≤ (t2 : ℝ) / S := by
    have hcd := div_le_cdivNat (a := ntLo * ntLo) hS_nat
    have hrew : r ^ 2 = ((ntLo * ntLo : ℕ) : ℝ) / S / S := by dsimp only [r]; push_cast; ring
    rw [hrew]; exact div_le_div_of_nonneg_right hcd hS_pos.le
  have ht2_half : r ^ 2 / 2 ≤ (cdivNat t2 2 : ℝ) / S := by
    have h1 : r ^ 2 / 2 ≤ ((t2 : ℝ) / 2) / S := by
      have : ((t2 : ℝ) / S) / 2 = ((t2 : ℝ) / 2) / S := by ring
      rw [← this]; exact div_le_div_of_nonneg_right ht2 (by norm_num)
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (b := 2) (by norm_num)) hS_pos.le)
  have ht3 : ((t3Lo / 6 : ℕ) : ℝ) / S ≤ r ^ 3 / 6 := by
    have hf1 : (t3Lo : ℝ) ≤ ((ntLo * ntLo * ntLo : ℕ) : ℝ) / ((SScale * SScale : ℕ) : ℝ) :=
      floor_div_le (by positivity)
    have hf2 : ((t3Lo / 6 : ℕ) : ℝ) ≤ (t3Lo : ℝ) / 6 := floor_div_le (b := 6) (by norm_num)
    have hrew : r ^ 3 / 6 = (((ntLo * ntLo * ntLo : ℕ) : ℝ) / ((SScale * SScale : ℕ) : ℝ) / 6) / S := by
      dsimp only [r]; push_cast [S]; ring
    rw [hrew]
    apply div_le_div_of_nonneg_right _ hS_pos.le
    exact le_trans hf2 (div_le_div_of_nonneg_right hf1 (by norm_num))
  have ht4 : r ^ 4 / 24 ≤ (cdivNat t4 24 : ℝ) / S := by
    have hsq : r ^ 4 ≤ ((t2 : ℝ) / S) ^ 2 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this]; exact pow_le_pow_left₀ (sq_nonneg r) ht2 2
    have hcd := div_le_cdivNat (a := t2 * t2) hS_nat
    have hrew : ((t2 : ℝ) / S) ^ 2 = ((t2 * t2 : ℕ) : ℝ) / S / S := by push_cast; ring
    rw [hrew] at hsq
    have ht4_le : r ^ 4 ≤ (t4 : ℝ) / S := le_trans hsq (div_le_div_of_nonneg_right hcd hS_pos.le)
    have h1 : r ^ 4 / 24 ≤ ((t4 : ℝ) / 24) / S := by
      have : ((t4 : ℝ) / S) / 24 = ((t4 : ℝ) / 24) / S := by ring
      rw [← this]; exact div_le_div_of_nonneg_right ht4_le (by norm_num)
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (b := 24) (by norm_num)) hS_pos.le)
  -- Show no Nat underflow in expNegUbNat: S - ntLo + cdivNat t2 2 ≥ t3Lo / 6!
  have hno_under : t3Lo / 6 ≤ SScale - ntLo + cdivNat t2 2 := by
    have ht3_le : t3Lo ≤ ntLo := by
      dsimp only [t3Lo]
      have h1 : ntLo * ntLo ≤ SScale * SScale := Nat.mul_le_mul hnt_le hnt_le
      have h2 : ntLo * ntLo * ntLo ≤ ntLo * (SScale * SScale) := by
        calc ntLo * ntLo * ntLo ≤ SScale * SScale * ntLo := Nat.mul_le_mul_right ntLo h1
          _ = ntLo * (SScale * SScale) := Nat.mul_comm _ _
      exact Nat.div_le_of_le_mul (by linarith)
    -- Also t3Lo / 6 ≤ t2 / 2 ≤ cdivNat t2 2? Even simpler: check directly in ℝ!
    have ht3_r : ((t3Lo / 6 : ℕ) : ℝ) ≤ (cdivNat t2 2 : ℝ) := by
      -- r^3 / 6 ≤ r^2 / 2 since r ≤ 1!
      have h1 : r ^ 3 / 6 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg r]
      have h2 : ((t3Lo / 6 : ℕ) : ℝ) / S ≤ (cdivNat t2 2 : ℝ) / S := le_trans ht3 (le_trans h1 ht2_half)
      exact (div_le_div_iff_of_pos_right hS_pos).mp h2
    have h3 : t3Lo / 6 ≤ cdivNat t2 2 := by exact_mod_cast ht3_r
    omega
  have hcast : (expNegUbNat ntLo : ℝ) / S =
      1 - r + (cdivNat t2 2 : ℝ) / S - ((t3Lo / 6 : ℕ) : ℝ) / S + (cdivNat t4 24 : ℝ) / S := by
    unfold expNegUbNat
    change (((SScale - ntLo + cdivNat t2 2 - t3Lo / 6 + cdivNat t4 24 : ℕ) : ℝ)) / S = _
    rw [Nat.cast_add, Nat.cast_sub hno_under, Nat.cast_add, Nat.cast_sub hnt_le]
    dsimp only [r, S]; field_simp [hS_pos.ne']
  rw [hcast]
  linarith

/-- Pure-`Nat` fixed-point upper bound for `log(1 + nc / S)` (`0 < nc ≤ 2 * S`). -/
def ln1pUbNat (nc : ℕ) : ℕ :=
  let S := SScale
  let u1 := cdivNat (nc * S) (2 * S + nc)
  let u2 := cdivNat (u1 * u1) S
  let u3 := cdivNat (u2 * u1) S
  let u5 := cdivNat (u3 * u2) S
  let u7 := cdivNat (u5 * u2) S
  let rem := cdivNat (u7 * S) (7 * (S - u2))
  2 * (u1 + cdivNat u3 3 + cdivNat u5 5 + rem)

private lemma log_one_add_le_ln1pUbNat {nc : ℕ} (hnc_le : nc ≤ 2 * SScale) :
    Real.log (1 + (nc : ℝ) / (SScale : ℝ)) ≤ (ln1pUbNat nc : ℝ) / (SScale : ℝ) := by
  set S : ℝ := (SScale : ℝ)
  have hS_pos : 0 < S := by norm_num [S, SScale]
  have hS_nat : 0 < SScale := by norm_num [SScale]
  set c : ℝ := (nc : ℝ) / S
  have hc0 : 0 ≤ c := by positivity
  have hlog := log_one_add_le_artanh7 hc0
  dsimp only at hlog
  set u := c / (2 + c)
  have hu0 : 0 ≤ u := by positivity
  set u1 := cdivNat (nc * SScale) (2 * SScale + nc)
  set u2 := cdivNat (u1 * u1) SScale
  set u3 := cdivNat (u2 * u1) SScale
  set u5 := cdivNat (u3 * u2) SScale
  set u7 := cdivNat (u5 * u2) SScale
  -- Since nc ≤ 2*S, u1 ≤ S/2 + 1 and u2 < S!
  have hu1_bound : u1 ≤ 600000 := by
    dsimp only [u1, cdivNat, SScale] at hnc_le ⊢
    exact Nat.div_le_of_le_mul (by omega)
  have hu2_lt : u2 < SScale := by
    dsimp only [u2, cdivNat]
    have : u1 * u1 ≤ 600000 * 600000 := Nat.mul_le_mul hu1_bound hu1_bound
    unfold SScale at this ⊢; omega
  have hu_le : u ≤ (u1 : ℝ) / S := by
    have hrew : u = ((nc * SScale : ℕ) : ℝ) / ((2 * SScale + nc : ℕ) : ℝ) / S := by
      dsimp only [u, c]; push_cast [S]; field_simp [hS_pos.ne', (by positivity : (2 * S + (nc : ℝ)) ≠ 0)]
    rw [hrew]
    exact div_le_div_of_nonneg_right (div_le_cdivNat (by omega)) hS_pos.le
  have hu2_le : u ^ 2 ≤ (u2 : ℝ) / S := by
    have h1 : u ^ 2 ≤ ((u1 : ℝ) / S) ^ 2 := pow_le_pow_left₀ hu0 hu_le 2
    have hrew : ((u1 : ℝ) / S) ^ 2 = ((u1 * u1 : ℕ) : ℝ) / S / S := by push_cast; ring
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat hS_nat) hS_pos.le)
  have hu3_le : u ^ 3 ≤ (u3 : ℝ) / S := by
    have h1 : u ^ 3 ≤ ((u2 : ℝ) / S) * ((u1 : ℝ) / S) := by
      rw [pow_succ]; exact mul_le_mul hu2_le hu_le hu0 (by positivity)
    have hrew : ((u2 : ℝ) / S) * ((u1 : ℝ) / S) = ((u2 * u1 : ℕ) : ℝ) / S / S := by push_cast; ring
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat hS_nat) hS_pos.le)
  have hu5_le : u ^ 5 ≤ (u5 : ℝ) / S := by
    have h1 : u ^ 5 ≤ ((u3 : ℝ) / S) * ((u2 : ℝ) / S) := by
      have : u ^ 5 = u ^ 3 * u ^ 2 := by ring
      rw [this]; exact mul_le_mul hu3_le hu2_le (sq_nonneg u) (by positivity)
    have hrew : ((u3 : ℝ) / S) * ((u2 : ℝ) / S) = ((u3 * u2 : ℕ) : ℝ) / S / S := by push_cast; ring
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat hS_nat) hS_pos.le)
  have hu7_le : u ^ 7 ≤ (u7 : ℝ) / S := by
    have h1 : u ^ 7 ≤ ((u5 : ℝ) / S) * ((u2 : ℝ) / S) := by
      have : u ^ 7 = u ^ 5 * u ^ 2 := by ring
      rw [this]; exact mul_le_mul hu5_le hu2_le (sq_nonneg u) (by positivity)
    have hrew : ((u5 : ℝ) / S) * ((u2 : ℝ) / S) = ((u5 * u2 : ℕ) : ℝ) / S / S := by push_cast; ring
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat hS_nat) hS_pos.le)
  have ht3 : u ^ 3 / 3 ≤ (cdivNat u3 3 : ℝ) / S := by
    have h1 : u ^ 3 / 3 ≤ ((u3 : ℝ) / 3) / S := by
      have : ((u3 : ℝ) / S) / 3 = ((u3 : ℝ) / 3) / S := by ring
      rw [← this]; exact div_le_div_of_nonneg_right hu3_le (by norm_num)
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (b := 3) (by norm_num)) hS_pos.le)
  have ht5 : u ^ 5 / 5 ≤ (cdivNat u5 5 : ℝ) / S := by
    have h1 : u ^ 5 / 5 ≤ ((u5 : ℝ) / 5) / S := by
      have : ((u5 : ℝ) / S) / 5 = ((u5 : ℝ) / 5) / S := by ring
      rw [← this]; exact div_le_div_of_nonneg_right hu5_le (by norm_num)
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (b := 5) (by norm_num)) hS_pos.le)
  have hrem : u ^ 7 / (7 * (1 - u ^ 2)) ≤ (cdivNat (u7 * SScale) (7 * (SScale - u2)) : ℝ) / S := by
    have hden_pos : (0 : ℝ) < ((SScale - u2 : ℕ) : ℝ) / S := by
      have : 0 < SScale - u2 := by omega
      positivity
    have h1mu2 : ((SScale - u2 : ℕ) : ℝ) / S ≤ 1 - u ^ 2 := by
      rw [Nat.cast_sub (le_of_lt hu2_lt)]
      have : ((SScale : ℝ) - (u2 : ℝ)) / S = 1 - (u2 : ℝ) / S := by
        dsimp only [S]; field_simp [hS_pos.ne']
      rw [this]; linarith
    have h1 : u ^ 7 / (7 * (1 - u ^ 2)) ≤ ((u7 : ℝ) / S) / (7 * (((SScale - u2 : ℕ) : ℝ) / S)) :=
      div_le_div₀ (by positivity) hu7_le (by positivity) (by linarith)
    have h2 : ((u7 : ℝ) / S) / (7 * (((SScale - u2 : ℕ) : ℝ) / S)) =
        (((u7 * SScale : ℕ) : ℝ) / ((7 * (SScale - u2) : ℕ) : ℝ)) / S := by
      have hne : ((SScale - u2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : SScale - u2 ≠ 0)
      push_cast [S]; field_simp [hS_pos.ne', hne]
    rw [h2] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (by omega)) hS_pos.le)
  have hcast : (ln1pUbNat nc : ℝ) / S =
      2 * ((u1 : ℝ) / S + (cdivNat u3 3 : ℝ) / S + (cdivNat u5 5 : ℝ) / S +
        (cdivNat (u7 * SScale) (7 * (SScale - u2)) : ℝ) / S) := by
    unfold ln1pUbNat; push_cast [S, u1, u2, u3, u5, u7]; ring
  rw [hcast]
  linarith

/-- Single subinterval pure-`Nat` certificate for `(d, k)`. -/
def checkIntervalNat (d k : ℕ) : Bool :=
  let S := SScale
  let q := d + 2
  let num := 99 * d * k
  let den := 4096 * (d + 1)
  let ea :=
    if 4096 ≤ num then
      expPosUbNat (cdivNat ((num - 4096) * S) den)
    else
      expNegUbNat (((4096 - num) * S) / den)
  let Ga := cdivNat (d * (4096 - 99 * k) * ea) (q * 4096)
  let nxB := cdivNat (d * (4096 + 99 * (k + 1)) * S) (4096 * (d + 1))
  let eb := expPosUbNat nxB
  let cb := cdivNat eb (d + 1)
  let lnCb := ln1pUbNat cb
  let zb := cdivNat ((S + cb) * lnCb) cb - S
  let h1 := cdivNat (S * S) (S - zb)
  let kBase := cdivNat (cb * (2 * S + cb)) (S + cb)
  let h2 := S + cdivNat (kBase * kBase) (4 * S)
  let t1 := cdivNat (cb * 1000) 2718
  let t2 := cdivNat (cb * cb * 1000000) (2 * 2718 * 2718 * S)
  let h3 := S + t1 + t2
  let Hb := cdivNat (cdivNat (h1 * h2) S * h3) S
  decide (0 < cb ∧ cb ≤ 2 * S ∧ zb < S ∧ 10 * q * Ga * Hb ≤ (10 * q - 1) * S * S)

def checkAllFiniteNat : Bool :=
  (List.range 35).all fun idx =>
    let d := idx + 1
    (List.range 16).all fun k => checkIntervalNat d k

/-- Pure-`Nat` kernel verification (`decide`, ZERO extra axioms!) of all `35 × 16 = 560` subintervals. -/
theorem checkAllFiniteNat_true : checkAllFiniteNat = true := by decide

/-- Soundness bridge: `checkIntervalNat d k = true` implies `PhiDef d (d + 2) y ≤ 1 - 1 / (10 * (d + 2))`
for every `y ∈ [99 k / 4096, 99 (k + 1) / 4096]`. -/
theorem phi_le_of_checkIntervalNat {d k : ℕ} (hd : 1 ≤ d) (hk : k < 16)
    (hchk : checkIntervalNat d k = true) {y : ℝ}
    (hya : (99 * (k : ℝ)) / 4096 ≤ y)
    (hyb : y ≤ (99 * ((k + 1 : ℕ) : ℝ)) / 4096) :
    PhiDef d (d + 2) y ≤ 1 - 1 / (10 * ((d + 2 : ℕ) : ℝ)) := by
  unfold checkIntervalNat at hchk
  simp only [decide_eq_true_eq] at hchk
  obtain ⟨hcb_pos, hcb_le2S, hzb_ltS, hprod_nat⟩ := hchk
  set S : ℝ := (SScale : ℝ)
  have hS_pos : 0 < S := by norm_num [S, SScale]
  have hS_nat : 0 < SScale := by norm_num [SScale]
  set qN : ℕ := d + 2
  set q : ℝ := (qN : ℝ)
  have hqR : q = (d : ℝ) + 2 := by dsimp only [q, qN]; push_cast; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hqm1_pos : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hqm1_eq : q - 1 = ((d + 1 : ℕ) : ℝ) := by push_cast [hqR]; ring
  set a : ℝ := (99 * (k : ℝ)) / 4096
  set b : ℝ := (99 * ((k + 1 : ℕ) : ℝ)) / 4096
  have ha0 : 0 ≤ a := by positivity
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (by omega : k + 1 ≤ 16)
    linarith
  have hy_lt1 : y < 1 := lt_of_le_of_lt hyb hb_lt1
  have h1ma_eq : 1 - a = ((4096 - 99 * k : ℕ) : ℝ) / 4096 := by
    dsimp only [a]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- Define exact Nat witnesses matching checkIntervalNat
  set num := 99 * d * k
  set den := 4096 * (d + 1)
  set ea := if 4096 ≤ num then expPosUbNat (cdivNat ((num - 4096) * SScale) den)
            else expNegUbNat (((4096 - num) * SScale) / den)
  set Ga := cdivNat (d * (4096 - 99 * k) * ea) (qN * 4096)
  set nxB := cdivNat (d * (4096 + 99 * (k + 1)) * SScale) (4096 * (d + 1))
  set eb := expPosUbNat nxB
  set cb := cdivNat eb (d + 1)
  set lnCb := ln1pUbNat cb
  set zb := cdivNat ((SScale + cb) * lnCb) cb - SScale
  set h1 := cdivNat (SScale * SScale) (SScale - zb)
  set kBase := cdivNat (cb * (2 * SScale + cb)) (SScale + cb)
  set h2 := SScale + cdivNat (kBase * kBase) (4 * SScale)
  set t1 := cdivNat (cb * 1000) 2718
  set t2 := cdivNat (cb * cb * 1000000) (2 * 2718 * 2718 * SScale)
  set h3 := SScale + t1 + t2
  set Hb := cdivNat (cdivNat (h1 * h2) SScale * h3) SScale
  -- Step 1: Bound exp((d*a - 1)/(q - 1)) ≤ ea / S
  have hea_le : Real.exp (((d : ℝ) * a - 1) / (q - 1)) ≤ (ea : ℝ) / S := by
    dsimp only [ea]
    split_ifs with hge
    · have harg_nn : 0 ≤ ((d : ℝ) * a - 1) / (q - 1) := by
        apply div_nonneg _ hqm1_pos.le
        have : (4096 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hge
        dsimp only [a, num] at this ⊢; push_cast at this; linarith
      have harg_eq : ((d : ℝ) * a - 1) / (q - 1) =
          (((num - 4096) * SScale : ℕ) : ℝ) / (den : ℝ) / S := by
        rw [hqm1_eq, Nat.cast_mul, Nat.cast_sub hge]
        dsimp only [a, num, den]; push_cast [S]
        field_simp [hS_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
      have harg_le : ((d : ℝ) * a - 1) / (q - 1) ≤
          (cdivNat ((num - 4096) * SScale) den : ℝ) / S := by
        rw [harg_eq]
        exact div_le_div_of_nonneg_right (div_le_cdivNat (by dsimp only [den]; omega)) hS_pos.le
      have hlt7 : cdivNat ((num - 4096) * SScale) den < 7 * SScale := by
        dsimp only [cdivNat, num, den, SScale]
        have h1 : 99 * d * k ≤ 99 * d * 15 := Nat.mul_le_mul_left _ (by omega)
        have h2 : (99 * d * k - 4096) * 1000000 + 4096 * (d + 1) - 1 <
            (4096 * (d + 1)) * (7 * 1000000) := by omega
        exact Nat.div_lt_of_lt_mul h2
      exact exp_le_expPosUbNat harg_nn harg_le hlt7
    · push Not at hge
      set tR := (1 - (d : ℝ) * a) / (q - 1)
      have hneg_eq : ((d : ℝ) * a - 1) / (q - 1) = -tR := by dsimp only [tR]; ring
      rw [hneg_eq]
      have htR_eq : tR = (((4096 - num) * SScale : ℕ) : ℝ) / (den : ℝ) / S := by
        dsimp only [tR]; rw [hqm1_eq, Nat.cast_mul, Nat.cast_sub (le_of_lt hge)]
        dsimp only [a, num, den]; push_cast [S]
        field_simp [hS_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
      have ht_ge : ((((4096 - num) * SScale) / den : ℕ) : ℝ) / S ≤ tR := by
        rw [htR_eq]
        exact div_le_div_of_nonneg_right (floor_div_le (by dsimp only [den]; omega)) hS_pos.le
      have hnt_le : ((4096 - num) * SScale) / den ≤ SScale := by
        apply Nat.div_le_of_le_mul
        dsimp only [den]
        have : 4096 - num ≤ 4096 * (d + 1) := by omega
        calc (4096 - num) * SScale ≤ 4096 * (d + 1) * SScale := Nat.mul_le_mul_right _ this
          _ = 4096 * (d + 1) * SScale := rfl
      exact exp_neg_le_expNegUbNat ht_ge hnt_le
  -- Step 2: Bound G(d, d+2, y) ≤ Ga / S
  have hG_le : ((d : ℝ) * (1 - y) / q) *
      (Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1)) * Real.exp (-1)) ≤ (Ga : ℝ) / S := by
    have harg : ((d : ℝ) + (d : ℝ) * y) / (q - 1) + (-1) = ((d : ℝ) * y - 1) / ((d : ℝ) + 1) := by
      rw [hqm1_eq]; push_cast; field_simp [(by linarith : (d : ℝ) + 1 ≠ 0)]; ring
    have hexp_eq : Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1)) * Real.exp (-1) =
        Real.exp ((d : ℝ) * y / ((d : ℝ) + 1)) * Real.exp (-1 / ((d : ℝ) + 1)) := by
      rw [← Real.exp_add, harg, ← Real.exp_add]; congr 1; ring
    have hanti := G_antitone d ha0 hya hy_lt1
    have hG1 : ((d : ℝ) * (1 - y) / q) *
        (Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1)) * Real.exp (-1)) ≤
        ((d : ℝ) / q) * (1 - a) * Real.exp (((d : ℝ) * a - 1) / (q - 1)) := by
      rw [hexp_eq]
      have harg_a : ((d : ℝ) * a - 1) / (q - 1) = (d : ℝ) * a / ((d : ℝ) + 1) + (-1 / ((d : ℝ) + 1)) := by
        rw [hqm1_eq]; push_cast; field_simp [(by linarith : (d : ℝ) + 1 ≠ 0)]; ring
      rw [harg_a, Real.exp_add]
      have hfac : 0 ≤ ((d : ℝ) / q) * Real.exp (-1 / ((d : ℝ) + 1)) := by positivity
      have hmul_anti := mul_le_mul_of_nonneg_left hanti hfac
      have hl : (d : ℝ) * (1 - y) / q * (Real.exp ((d : ℝ) * y / ((d : ℝ) + 1)) * Real.exp (-1 / ((d : ℝ) + 1))) =
          ((d : ℝ) / q * Real.exp (-1 / ((d : ℝ) + 1))) * ((1 - y) * Real.exp ((d : ℝ) * y / ((d : ℝ) + 1))) := by ring
      have hr : (d : ℝ) / q * (1 - a) * (Real.exp ((d : ℝ) * a / ((d : ℝ) + 1)) * Real.exp (-1 / ((d : ℝ) + 1))) =
          ((d : ℝ) / q * Real.exp (-1 / ((d : ℝ) + 1))) * ((1 - a) * Real.exp ((d : ℝ) * a / ((d : ℝ) + 1))) := by ring
      rw [hl, hr]; exact hmul_anti
    have h1ma_nn : 0 ≤ 1 - a := by linarith
    have hG2 := mul_le_mul_of_nonneg_left hea_le (mul_nonneg (div_nonneg hd_pos.le hq_pos.le) h1ma_nn)
    have hrew : ((d : ℝ) / q) * (1 - a) * ((ea : ℝ) / S) =
        (((d * (4096 - 99 * k) * ea : ℕ) : ℝ) / ((qN * 4096 : ℕ) : ℝ)) / S := by
      rw [h1ma_eq]; dsimp only [q]; push_cast; ring
    rw [hrew] at hG2
    exact le_trans hG1 (le_trans hG2 (div_le_div_of_nonneg_right (div_le_cdivNat (by dsimp only [qN]; omega)) hS_pos.le))
  -- Step 3: Bound c(y) ≤ cb / S
  set cR := Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1)) / (q - 1)
  have hcR_pos : 0 < cR := div_pos (Real.exp_pos _) hqm1_pos
  have hc_le : cR ≤ (cb : ℝ) / S := by
    have harg_nn : 0 ≤ ((d : ℝ) + (d : ℝ) * y) / (q - 1) :=
      div_nonneg (add_nonneg hd_pos.le (mul_nonneg hd_pos.le (le_trans ha0 hya))) hqm1_pos.le
    have harg_le1 : ((d : ℝ) + (d : ℝ) * y) / (q - 1) ≤ (d : ℝ) * (1 + b) / (q - 1) := by
      apply div_le_div_of_nonneg_right _ hqm1_pos.le
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hyb hd_pos.le)
    have harg_eq : (d : ℝ) * (1 + b) / (q - 1) =
        (((d * (4096 + 99 * (k + 1)) * SScale : ℕ) : ℝ) / ((4096 * (d + 1) : ℕ) : ℝ)) / S := by
      rw [hqm1_eq]; dsimp only [b]; push_cast [S]
      field_simp [hS_pos.ne', (by linarith : (d : ℝ) + 1 ≠ 0)]
    have harg_le2 : ((d : ℝ) + (d : ℝ) * y) / (q - 1) ≤ (nxB : ℝ) / S := by
      refine le_trans harg_le1 ?_
      rw [harg_eq]
      exact div_le_div_of_nonneg_right (div_le_cdivNat (by omega)) hS_pos.le
    have hnxB_lt7 : nxB < 7 * SScale := by
      dsimp only [nxB, cdivNat, SScale]
      have hk16 : k + 1 ≤ 16 := by omega
      have h1 : 4096 + 99 * (k + 1) ≤ 4096 + 99 * 16 := by omega
      have h2 : d * (4096 + 99 * (k + 1)) ≤ d * (4096 + 99 * 16) := Nat.mul_le_mul_left d h1
      have h3 : d * (4096 + 99 * (k + 1)) * 1000000 + 4096 * (d + 1) - 1 <
          (4096 * (d + 1)) * (7 * 1000000) := by omega
      exact Nat.div_lt_of_lt_mul h3
    have heb_le : Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1)) ≤ (eb : ℝ) / S :=
      exp_le_expPosUbNat harg_nn harg_le2 hnxB_lt7
    have h1 : cR ≤ ((eb : ℝ) / ((d + 1 : ℕ) : ℝ)) / S := by
      dsimp only [cR]
      have hstep := div_le_div_of_nonneg_right heb_le hqm1_pos.le
      have hrew : ((eb : ℝ) / S) / (q - 1) = ((eb : ℝ) / ((d + 1 : ℕ) : ℝ)) / S := by
        rw [hqm1_eq]; ring
      exact le_trans hstep hrew.le
    exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (by omega)) hS_pos.le)
  -- Step 4: Bound zDef(cb / S) ≤ zb / S < 1 and HDef(cR) ≤ HDef(cb / S) ≤ Hb / S!
  set cbR : ℝ := (cb : ℝ) / S
  have hcbR_pos : 0 < cbR := div_pos (Nat.cast_pos.mpr hcb_pos) hS_pos
  have hzb_le : zDef cbR ≤ (zb : ℝ) / S := by
    unfold zDef
    have hln := log_one_add_le_ln1pUbNat hcb_le2S
    have h1cb_pos : 0 ≤ 1 / cbR + 1 := by positivity
    have h1 : (1 / cbR + 1) * Real.log (1 + cbR) - 1 ≤ (1 / cbR + 1) * ((lnCb : ℝ) / S) - 1 := by
      linarith [mul_le_mul_of_nonneg_left hln h1cb_pos]
    have h2 : (1 / cbR + 1) * ((lnCb : ℝ) / S) =
        ((((SScale + cb) * lnCb : ℕ) : ℝ) / (cb : ℝ)) / S := by
      dsimp only [cbR]; push_cast [S]
      have hcb_ne : (cb : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcb_pos).ne'
      field_simp [hS_pos.ne', hcb_ne]
    rw [h2] at h1
    have hcd := div_le_cdivNat (a := (SScale + cb) * lnCb) hcb_pos
    have hgeS : SScale ≤ cdivNat ((SScale + cb) * lnCb) cb := by
      have hpos_z := zDef_pos hcbR_pos
      unfold zDef at hpos_z
      have hgt1 : 1 < (cdivNat ((SScale + cb) * lnCb) cb : ℝ) / S := by
        have hstep := le_trans h1 (sub_le_sub_right (div_le_div_of_nonneg_right hcd hS_pos.le) 1)
        linarith
      have hgtS : S < (cdivNat ((SScale + cb) * lnCb) cb : ℝ) := (one_lt_div hS_pos).mp hgt1
      have : SScale < cdivNat ((SScale + cb) * lnCb) cb := Nat.cast_lt.mp hgtS
      exact le_of_lt this
    have hcast_zb : (zb : ℝ) / S = (cdivNat ((SScale + cb) * lnCb) cb : ℝ) / S - 1 := by
      dsimp only [zb]; rw [Nat.cast_sub hgeS]; dsimp only [S]; field_simp [hS_pos.ne']
    rw [hcast_zb]
    linarith [div_le_div_of_nonneg_right hcd hS_pos.le]
  have hzb_lt1 : (zb : ℝ) / S < 1 := by
    rw [div_lt_one hS_pos]; exact Nat.cast_lt.mpr hzb_ltS
  have hH_mono : HDef cR ≤ HDef cbR := HDef_mono hcR_pos hc_le (lt_of_le_of_lt hzb_le hzb_lt1)
  have hH_le : HDef cbR ≤ (Hb : ℝ) / S := by
    unfold HDef
    -- Factor 1: 1 / (1 - zDef cbR) ≤ h1 / S
    have hf1 : 1 / (1 - zDef cbR) ≤ (h1 : ℝ) / S := by
      have h1_a : 1 / (1 - zDef cbR) ≤ 1 / (1 - (zb : ℝ) / S) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h1_b : 1 / (1 - (zb : ℝ) / S) =
          (((SScale * SScale : ℕ) : ℝ) / ((SScale - zb : ℕ) : ℝ)) / S := by
        rw [Nat.cast_sub (le_of_lt hzb_ltS)]; push_cast [S]
        have hne : S - (zb : ℝ) ≠ 0 := by
          have : (zb : ℝ) < S := Nat.cast_lt.mpr hzb_ltS
          linarith
        field_simp [hS_pos.ne', hne]
      rw [h1_b] at h1_a
      exact le_trans h1_a (div_le_div_of_nonneg_right (div_le_cdivNat (by omega)) hS_pos.le)
    -- Factor 2: 1 + cbR²(2 + cbR)² / (4(1 + cbR)²) ≤ h2 / S
    have hf2 : 1 + cbR ^ 2 * (2 + cbR) ^ 2 / (4 * (1 + cbR) ^ 2) ≤ (h2 : ℝ) / S := by
      have hkb : cbR * (2 + cbR) / (1 + cbR) ≤ (kBase : ℝ) / S := by
        have hrew : cbR * (2 + cbR) / (1 + cbR) =
            (((cb * (2 * SScale + cb) : ℕ) : ℝ) / ((SScale + cb : ℕ) : ℝ)) / S := by
          dsimp only [cbR]; push_cast [S]
          have hne : S + (cb : ℝ) ≠ 0 := by positivity
          field_simp [hS_pos.ne', hne]
        rw [hrew]
        exact div_le_div_of_nonneg_right (div_le_cdivNat (by omega)) hS_pos.le
      have hsq : (cbR * (2 + cbR) / (1 + cbR)) ^ 2 / 4 ≤ (cdivNat (kBase * kBase) (4 * SScale) : ℝ) / S := by
        have h1 : (cbR * (2 + cbR) / (1 + cbR)) ^ 2 / 4 ≤ ((kBase : ℝ) / S) ^ 2 / 4 := by
          have : (cbR * (2 + cbR) / (1 + cbR)) ^ 2 ≤ ((kBase : ℝ) / S) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hkb 2
          linarith
        have hrew : ((kBase : ℝ) / S) ^ 2 / 4 =
            (((kBase * kBase : ℕ) : ℝ) / ((4 * SScale : ℕ) : ℝ)) / S := by
          push_cast [S]; ring
        rw [hrew] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (by norm_num [SScale])) hS_pos.le)
      have heq1 : cbR ^ 2 * (2 + cbR) ^ 2 / (4 * (1 + cbR) ^ 2) =
          (cbR * (2 + cbR) / (1 + cbR)) ^ 2 / 4 := by
        field_simp [(by linarith : (1 + cbR) ≠ 0)]
      have hcast_h2 : (h2 : ℝ) / S = 1 + (cdivNat (kBase * kBase) (4 * SScale) : ℝ) / S := by
        dsimp only [h2]; push_cast [S]; field_simp [hS_pos.ne']
      rw [heq1, hcast_h2]; linarith
    -- Factor 3: 1 + cbR e⁻¹ + cbR² e⁻² / 2 ≤ h3 / S
    have hf3 : 1 + cbR * Real.exp (-1) + cbR ^ 2 * Real.exp (-2) / 2 ≤ (h3 : ℝ) / S := by
      have heinv1 : Real.exp (-1) ≤ 1000 / 2718 := by
        rw [Real.exp_neg, ← one_div]
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2718 / 1000) exp_one_ge]
      have heinv2 : Real.exp (-2) ≤ 1000000 / (2718 * 2718) := by
        have h2eq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        rw [h2eq]
        have : (1000 / 2718 : ℝ) * (1000 / 2718) = 1000000 / (2718 * 2718) := by ring
        rw [← this]
        exact mul_le_mul heinv1 heinv1 (Real.exp_pos _).le (by norm_num)
      have ht1_le : cbR * Real.exp (-1) ≤ (t1 : ℝ) / S := by
        have h1 := mul_le_mul_of_nonneg_left heinv1 hcbR_pos.le
        have hrew : cbR * (1000 / 2718) = (((cb * 1000 : ℕ) : ℝ) / (2718 : ℕ)) / S := by
          dsimp only [cbR]; push_cast; ring
        rw [hrew] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (b := 2718) (by norm_num)) hS_pos.le)
      have ht2_le : cbR ^ 2 * Real.exp (-2) / 2 ≤ (t2 : ℝ) / S := by
        have h1 : cbR ^ 2 * Real.exp (-2) / 2 ≤ cbR ^ 2 * (1000000 / (2718 * 2718)) / 2 := by
          have := mul_le_mul_of_nonneg_left heinv2 (sq_nonneg cbR); linarith
        have hrew : cbR ^ 2 * (1000000 / (2718 * 2718)) / 2 =
            (((cb * cb * 1000000 : ℕ) : ℝ) / ((2 * 2718 * 2718 * SScale : ℕ) : ℝ)) / S := by
          dsimp only [cbR]; push_cast [S]; ring
        rw [hrew] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right (div_le_cdivNat (by norm_num [SScale])) hS_pos.le)
      have hcast_h3 : (h3 : ℝ) / S = 1 + (t1 : ℝ) / S + (t2 : ℝ) / S := by
        dsimp only [h3]; push_cast [S]; field_simp [hS_pos.ne']
      rw [hcast_h3]; linarith
    -- Multiply hf1, hf2, hf3 and ceil through cdivNat!
    have h12 : (1 / (1 - zDef cbR)) * (1 + cbR ^ 2 * (2 + cbR) ^ 2 / (4 * (1 + cbR) ^ 2)) ≤
        (cdivNat (h1 * h2) SScale : ℝ) / S := by
      have hm := mul_le_mul hf1 hf2 (by positivity) (by positivity)
      have hrew : ((h1 : ℝ) / S) * ((h2 : ℝ) / S) = ((h1 * h2 : ℕ) : ℝ) / S / S := by push_cast; ring
      rw [hrew] at hm
      exact le_trans hm (div_le_div_of_nonneg_right (div_le_cdivNat hS_nat) hS_pos.le)
    have h123 := mul_le_mul h12 hf3 (by positivity) (by positivity)
    have hrew : ((cdivNat (h1 * h2) SScale : ℝ) / S) * ((h3 : ℝ) / S) =
        (((cdivNat (h1 * h2) SScale * h3 : ℕ) : ℝ) / S) / S := by push_cast; ring
    rw [hrew] at h123
    exact le_trans h123 (div_le_div_of_nonneg_right (div_le_cdivNat hS_nat) hS_pos.le)
  -- Step 5: Combine Ga / S * Hb / S ≤ 1 - 1 / (10 * q) from hprod_nat!
  have hH_nn : 0 ≤ HDef cR := by
    unfold HDef
    have hz_lt1 : zDef cR < 1 := lt_of_le_of_lt (zDef_mono hcR_pos hcbR_pos hc_le)
      (lt_of_le_of_lt hzb_le hzb_lt1)
    have : 0 < 1 - zDef cR := by linarith
    positivity
  unfold PhiDef
  have hmul : ((d : ℝ) * (1 - y) / q) * (Real.exp (((d : ℝ) + (d : ℝ) * y) / (q - 1)) * Real.exp (-1)) *
      HDef cR ≤ ((Ga : ℝ) / S) * ((Hb : ℝ) / S) :=
    mul_le_mul hG_le (le_trans hH_mono hH_le) hH_nn (by positivity)
  have hfinal : ((Ga : ℝ) / S) * ((Hb : ℝ) / S) ≤ 1 - 1 / (10 * q) := by
    have hR : (10 : ℝ) * q * (Ga : ℝ) * (Hb : ℝ) ≤ (10 * q - 1) * S * S := by
      have hcast : ((10 * qN * Ga * Hb : ℕ) : ℝ) ≤ (((10 * qN - 1) * SScale * SScale : ℕ) : ℝ) :=
        Nat.cast_le.mpr hprod_nat
      have hsub : ((10 * qN - 1 : ℕ) : ℝ) = 10 * q - 1 := by
        rw [Nat.cast_sub (by dsimp only [qN]; omega)]; push_cast [q]; ring
      simp only [Nat.cast_mul, hsub] at hcast
      push_cast [q, S] at hcast ⊢
      linarith
    have hden_pos : 0 < 10 * q * S * S := by positivity
    have hrew : 1 - 1 / (10 * q) = (10 * q - 1) * S * S / (10 * q * S * S) := by
      field_simp [hq_pos.ne', hS_pos.ne']
    rw [hrew, le_div_iff₀ hden_pos]
    have hlhs : ((Ga : ℝ) / S) * ((Hb : ℝ) / S) * (10 * q * S * S) =
        10 * q * (Ga : ℝ) * (Hb : ℝ) := by
      field_simp [hS_pos.ne']
    linarith
  exact le_trans hmul hfinal

/-- Finite range `1 ≤ d ≤ 35` theorem proved from `checkAllFiniteNat_true`. -/
theorem master_scalar_finite {d : ℕ} (hd1 : 1 ≤ d) (hd35 : d ≤ 35) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 2 * Real.log 2 - 1) :
    PhiDef d (d + 2) y ≤ 1 - 1 / (10 * ((d + 2 : ℕ) : ℝ)) := by
  have hy_top : y ≤ (99 / 256 : ℝ) := le_trans hy1 zmax_le_99_div_256
  set t := y * 4096 / 99
  have ht0 : 0 ≤ t := by positivity
  let k : ℕ := min 15 (Nat.floor t)
  have hk_lt : k < 16 := by omega
  have hya : (99 * (k : ℝ)) / 4096 ≤ y := by
    have hk_le : (k : ℝ) ≤ t := by
      have h1 : k ≤ Nat.floor t := Nat.min_le_right 15 _
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le ht0)
    dsimp only [t] at hk_le
    linarith
  have hyb : y ≤ (99 * ((k + 1 : ℕ) : ℝ)) / 4096 := by
    by_cases hfl : Nat.floor t ≤ 15
    · have hk_eq : k = Nat.floor t := Nat.min_eq_right hfl
      rw [hk_eq]
      have hlt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      dsimp only [t] at hlt
      push_cast; linarith
    · have hk_eq : k = 15 := Nat.min_eq_left (by omega)
      rw [hk_eq]; push_cast; linarith
  have hchk : checkIntervalNat d k = true := by
    have hall := checkAllFiniteNat_true
    unfold checkAllFiniteNat at hall
    rw [List.all_eq_true] at hall
    have hmem_d : d - 1 ∈ List.range 35 := List.mem_range.mpr (by omega)
    have hall_k := hall (d - 1) hmem_d
    have hd_eq : d - 1 + 1 = d := by omega
    dsimp only at hall_k
    rw [hd_eq, List.all_eq_true] at hall_k
    exact hall_k k (List.mem_range.mpr hk_lt)
  exact phi_le_of_checkIntervalNat hd1 hk_lt hchk hya hyb

/-- Helper: `exp((d / (d + 1)) * log 4) ≤ d + 1` for all `d ≥ 1`. -/
private lemma exp_pow4_le_add_one {d : ℕ} (hd : 1 ≤ d) :
    Real.exp ((d : ℝ) / ((d : ℝ) + 1) * Real.log 4) ≤ (d : ℝ) + 1 := by
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) * Real.log 4 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h1, Real.exp_log (by norm_num)]; norm_num
  · by_cases hd2 : d = 2
    · subst hd2
      have h3 : Real.exp (2 / 3 * Real.log 4) ^ 3 ≤ 3 ^ 3 := by
        rw [← Real.exp_nat_mul]
        have h2 : (3 : ℕ) * (2 / 3 * Real.log 4) = Real.log 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        rw [h2, Real.exp_log (by norm_num)]; norm_num
      have hle3 : Real.exp (2 / 3 * Real.log 4) ≤ 3 := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
        linarith
      norm_num at hle3 ⊢; exact hle3
    · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
      have hlt1 : (d : ℝ) / ((d : ℝ) + 1) * Real.log 4 ≤ Real.log 4 := by
        have hdiv : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      calc Real.exp ((d : ℝ) / ((d : ℝ) + 1) * Real.log 4)
          ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr hlt1
        _ = 4 := Real.exp_log (by norm_num)
        _ ≤ (d : ℝ) + 1 := by linarith

/-- **Master Scalar Contraction Theorem:**
For ALL integers `d ≥ 1`, ALL integers `q ≥ d + 2`, and ALL `y ∈ [0, 2 log 2 - 1]`,
`PhiDef d q y ≤ 1 - 1 / (10 * q)`. -/
theorem master_scalar_contraction {d q : ℕ} (hd : 1 ≤ d) (hq : d + 2 ≤ q) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 2 * Real.log 2 - 1) :
    PhiDef d q y ≤ 1 - 1 / (10 * (q : ℝ)) := by
  have hmono_q : PhiDef d q y ≤ PhiDef d (d + 2) y := by
    unfold PhiDef
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hq0_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
    have hq_ge : ((d + 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hq0_pos hq_ge
    have hqm1_ge : ((d + 2 : ℕ) : ℝ) - 1 ≤ (q : ℝ) - 1 := by linarith
    have hq0m1_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := lt_of_lt_of_le hq0m1_pos hqm1_ge
    have hy_lt1 : y < 1 := by linarith [zmax_le_99_div_256]
    have h1my : 0 ≤ 1 - y := by linarith
    set xi_q := Real.exp (((d : ℝ) + (d : ℝ) * y) / ((q : ℝ) - 1))
    set xi_0 := Real.exp (((d : ℝ) + (d : ℝ) * y) / (((d + 2 : ℕ) : ℝ) - 1))
    set c_q := xi_q / ((q : ℝ) - 1)
    set c_0 := xi_0 / (((d + 2 : ℕ) : ℝ) - 1)
    have hxi_le : xi_q ≤ xi_0 := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_left (by positivity) hq0m1_pos hqm1_ge
    have hc_le : c_q ≤ c_0 :=
      div_le_div₀ (Real.exp_pos _).le hxi_le hq0m1_pos hqm1_ge
    have hc0_le1 : c_0 ≤ 1 := by
      dsimp only [c_0, xi_0]
      rw [div_le_one hq0m1_pos]
      have heq : ((d + 2 : ℕ) : ℝ) - 1 = (d : ℝ) + 1 := by push_cast; ring
      rw [heq]
      have hl4 : 2 * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have harg : ((d : ℝ) + (d : ℝ) * y) / ((d : ℝ) + 1) ≤ (d : ℝ) / ((d : ℝ) + 1) * Real.log 4 := by
        rw [← hl4]
        have h1 : (d : ℝ) + (d : ℝ) * y ≤ (d : ℝ) * (2 * Real.log 2) := by nlinarith
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
        have hrew : (d : ℝ) * (2 * Real.log 2) / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) * (2 * Real.log 2) := by ring
        linarith
      exact le_trans (Real.exp_le_exp.mpr harg) (exp_pow4_le_add_one hd)
    have hc_q_pos : 0 < c_q := by positivity
    have hc_0_pos : 0 < c_0 := by positivity
    have hz_c0 : zDef c_0 < 1 := by
      have hle := zDef_mono hc_0_pos (by norm_num) hc0_le1
      rw [zDef_one] at hle
      linarith [zmax_le_99_div_256]
    have hH_le : HDef c_q ≤ HDef c_0 := HDef_mono hc_q_pos hc_le hz_c0
    have hH_nn : 0 ≤ HDef c_q := by
      unfold HDef
      have hz_lt1 : zDef c_q < 1 := lt_of_le_of_lt (zDef_mono hc_q_pos hc_0_pos hc_le) hz_c0
      have : 0 < 1 - zDef c_q := by linarith
      positivity
    have hfrac_le : (d : ℝ) * (1 - y) / (q : ℝ) ≤ (d : ℝ) * (1 - y) / ((d + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hq0_pos hq_ge
    have h12 : ((d : ℝ) * (1 - y) / (q : ℝ)) * (xi_q * Real.exp (-1)) ≤
        ((d : ℝ) * (1 - y) / ((d + 2 : ℕ) : ℝ)) * (xi_0 * Real.exp (-1)) :=
      mul_le_mul hfrac_le (mul_le_mul_of_nonneg_right hxi_le (Real.exp_pos _).le)
        (by positivity) (by positivity)
    exact mul_le_mul h12 hH_le hH_nn (by positivity)
  have hbase : PhiDef d (d + 2) y ≤ 1 - 1 / (10 * ((d + 2 : ℕ) : ℝ)) := by
    by_cases hle35 : d ≤ 35
    · exact master_scalar_finite hd hle35 hy0 hy1
    · exact master_scalar_tail (by omega) hy0 hy1
  have htarget : 1 - 1 / (10 * ((d + 2 : ℕ) : ℝ)) ≤ 1 - 1 / (10 * (q : ℝ)) := by
    have hq_ge : ((d + 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hinv : 1 / (10 * (q : ℝ)) ≤ 1 / (10 * ((d + 2 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact le_trans hmono_q (le_trans hbase htarget)

/-! ## Section 4: Sharpened AM-GM Partition-Function Bound & Domain Invariance -/

/-- Tree recursion map `g_c(p) = (∏_i (1 - p_i(c))) / ∑_b ∏_i (1 - p_i(b))`. -/
noncomputable def treeRec {d q : ℕ} (p : Fin d → Fin q → ℝ) (c : Fin q) : ℝ :=
  (∏ i : Fin d, (1 - p i c)) / ∑ b : Fin q, ∏ i : Fin d, (1 - p i b)

/-- Inductive upper bound `c_v = xi_v / (q - 1) ≤ 1` whenever `q ≥ d + 2` and `ζ_i ≤ 2 log 2 - 1`. -/
theorem cv_le_one {d q : ℕ} (hd : 1 ≤ d) (hq : d + 2 ≤ q) (ζ : Fin d → ℝ)
    (hζ_hi : ∀ i, ζ i ≤ 2 * Real.log 2 - 1) :
    Real.exp (((d : ℝ) + ∑ i : Fin d, ζ i) / ((q : ℝ) - 1)) / ((q : ℝ) - 1) ≤ 1 := by
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsum : (d : ℝ) + ∑ i : Fin d, ζ i ≤ (d : ℝ) * (2 * Real.log 2) := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hζ_hi i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hqm1_ge : (d : ℝ) + 1 ≤ (q : ℝ) - 1 := by
    have : ((d + 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    push_cast at this; linarith
  rw [div_le_one hqm1_pos]
  have hl4 : 2 * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have harg : ((d : ℝ) + ∑ i : Fin d, ζ i) / ((q : ℝ) - 1) ≤
      (d : ℝ) / ((d : ℝ) + 1) * Real.log 4 := by
    rw [← hl4]
    calc ((d : ℝ) + ∑ i : Fin d, ζ i) / ((q : ℝ) - 1)
        ≤ ((d : ℝ) * (2 * Real.log 2)) / ((d : ℝ) + 1) :=
          div_le_div₀ (by positivity) hsum (by positivity) hqm1_ge
      _ = (d : ℝ) / ((d : ℝ) + 1) * (2 * Real.log 2) := by ring
  exact le_trans (Real.exp_le_exp.mpr harg) (le_trans (exp_pow4_le_add_one hd) hqm1_ge)

/-- Elementary monotonicity: `x ↦ -log(1 - x) / x` is increasing on `(0, 1)`, hence
`-log(1 - x) ≤ (-log(1 - m) / m) * x` for all `0 ≤ x ≤ m < 1`. -/
private lemma neg_log_one_sub_chord {x m : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m) (hm1 : m < 1) :
    -Real.log (1 - x) ≤ (-Real.log (1 - m) / m) * x := by
  by_cases hx_zero : x = 0
  · subst hx_zero; simp
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
  have hm_pos : 0 < m := lt_of_lt_of_le hx_pos hxm
  let f : ℝ → ℝ := fun t => -Real.log (1 - t) / t
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((t / (1 - t) + Real.log (1 - t)) / t ^ 2) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have ht_pos : 0 < t := ht.1
    have hnum : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 / (1 - t)) t := by
      convert ((hasDerivAt_one_sub t).log h1mt.ne').neg using 1; ring
    convert hnum.div (hasDerivAt_id' t) ht_pos.ne' using 1
    field_simp [ht_pos.ne', h1mt.ne']; ring
  have hmono : MonotoneOn f (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hlog : -Real.log (1 - t) ≤ t / (1 - t) := by
        have h := Real.log_le_sub_one_of_pos (x := (1 - t)⁻¹) (inv_pos.mpr h1mt)
        rw [Real.log_inv] at h
        have hrew : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1mt.ne']; ring
        linarith
      have hnum_nn : 0 ≤ t / (1 - t) + Real.log (1 - t) := by linarith
      positivity
  have hle := hmono ⟨hx_pos, lt_of_le_of_lt hxm hm1⟩ ⟨hm_pos, hm1⟩ hxm
  dsimp only [f] at hle
  exact (div_le_iff₀ hx_pos).mp hle

/-- Sharpened AM-GM partition-function lower bound, marginal bound, convex domain invariance,
and coupled diagonal bound `g_c s_c / (1 - g_c)² ≤ (ξ / (e q)) (1 + c/e + c²/(2e²))`. -/
theorem sharpened_marginal_and_diag_bound {d q : ℕ} (hd : 1 ≤ d) (hq : d + 2 ≤ q)
    (ζ : Fin d → ℝ) (_hζ_lo : ∀ i, 0 ≤ ζ i) (hζ_hi : ∀ i, ζ i ≤ 2 * Real.log 2 - 1)
    (p : Fin d → Fin q → ℝ)
    (hp_lo : ∀ i c, 0 ≤ p i c) (hp_hi : ∀ i c, p i c < 1)
    (hp_ent : ∀ i, ∑ c : Fin q, -Real.log (1 - p i c) ≤ 1 + ζ i) :
    let xi := Real.exp (((d : ℝ) + ∑ i : Fin d, ζ i) / ((q : ℝ) - 1))
    let cv := xi / ((q : ℝ) - 1)
    let mv := cv / (1 + cv)
    (∀ c : Fin q, 0 < treeRec p c) ∧
    (∑ c : Fin q, treeRec p c = 1) ∧
    (∀ c : Fin q, treeRec p c ≤ mv) ∧
    (mv ≤ 1 / 2) ∧
    (∑ c : Fin q, -Real.log (1 - treeRec p c) ≤ 1 + zDef cv) ∧
    (∀ c : Fin q, treeRec p c * (∑ i : Fin d, p i c) / (1 - treeRec p c) ^ 2 ≤
      (xi * Real.exp (-1) / (q : ℝ)) * (1 + cv * Real.exp (-1) + cv ^ 2 * Real.exp (-2) / 2)) := by
  intro xi cv mv
  have hq3 : 3 ≤ q := by omega
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hxi_pos : 0 < xi := Real.exp_pos _
  have hcv_pos : 0 < cv := div_pos hxi_pos hqm1_pos
  have hcv_le1 : cv ≤ 1 := cv_le_one hd hq ζ hζ_hi
  have hmv_le : mv ≤ 1 / 2 := by
    dsimp only [mv]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let u : Fin q → ℝ := fun c => ∏ i : Fin d, (1 - p i c)
  have hu_pos : ∀ c, 0 < u c := fun c => prod_pos fun i _ => by linarith [hp_hi i c]
  have hu_le1 : ∀ c, u c ≤ 1 := fun c => by
    dsimp only [u]
    exact (Finset.prod_induction (fun i => 1 - p i c) (fun x => 0 ≤ x ∧ x ≤ 1)
      (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ => ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
      ⟨by norm_num, le_rfl⟩
      (fun i _ => ⟨by linarith [hp_hi i c], by linarith [hp_lo i c]⟩)).2
  set Z := ∑ b : Fin q, u b
  have hZ_pos : 0 < Z := by
    have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun b _ => hu_pos b) hne
  have hg_pos : ∀ c, 0 < treeRec p c := fun c => div_pos (hu_pos c) hZ_pos
  have hg_sum : ∑ c : Fin q, treeRec p c = 1 := by
    unfold treeRec
    rw [← sum_div, div_self hZ_pos.ne']
  have hZ_lb : ∀ c : Fin q,
      u c + ((q : ℝ) - 1) * Real.exp (-Real.log (u c) / ((q : ℝ) - 1)) / xi ≤ Z := by
    intro c
    have hsplit : Z = u c + ∑ b ∈ Finset.univ.erase c, u b := by
      dsimp only [Z]
      rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ c)]
    rw [hsplit]
    apply add_le_add_right
    -- Wait: add_le_add_left needs same left term u c!
    set S := Finset.univ.erase c
    have hcard : (S.card : ℝ) = (q : ℝ) - 1 := by
      have hc1 : S.card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      rw [hc1, Nat.cast_sub (by omega)]; norm_num
    set avg := (∑ b ∈ S, Real.log (u b)) / ((q : ℝ) - 1)
    have hjensen : ((q : ℝ) - 1) * Real.exp avg ≤ ∑ b ∈ S, u b := by
      have hterm : ∀ b ∈ S, Real.exp avg * (1 + (Real.log (u b) - avg)) ≤ u b := by
        intro b _
        have h1 := Real.add_one_le_exp (Real.log (u b) - avg)
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos avg).le
        rw [← Real.exp_add, add_sub_cancel, Real.exp_log (hu_pos b)] at hmul
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hlhs : ∑ b ∈ S, Real.exp avg * (1 + (Real.log (u b) - avg)) =
          ((q : ℝ) - 1) * Real.exp avg := by
        rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul, mul_one, hcard]
        have hsum_avg : ∑ b ∈ S, Real.log (u b) = ((q : ℝ) - 1) * avg := by
          dsimp only [avg]; field_simp [hqm1_pos.ne']
        rw [hsum_avg]; ring
      linarith
    have htot_log : ∑ b : Fin q, Real.log (u b) =
        ∑ i : Fin d, ∑ b : Fin q, Real.log (1 - p i b) := by
      have hlog_u : ∀ b, Real.log (u b) = ∑ i : Fin d, Real.log (1 - p i b) := fun b =>
        Real.log_prod fun i _ => (by linarith [hp_hi i b] : 1 - p i b ≠ 0)
      simp_rw [hlog_u]
      exact Finset.sum_comm
    have htot_ge : -((d : ℝ) + ∑ i : Fin d, ζ i) ≤ ∑ b : Fin q, Real.log (u b) := by
      rw [htot_log]
      have hi : ∀ i : Fin d, -(1 + ζ i) ≤ ∑ b : Fin q, Real.log (1 - p i b) := by
        intro i
        have h := hp_ent i
        rw [sum_neg_distrib] at h
        linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
      simp only [sum_neg_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsum
      linarith
    have hS_log : ∑ b ∈ S, Real.log (u b) = (∑ b : Fin q, Real.log (u b)) - Real.log (u c) := by
      dsimp only [S]
      have := Finset.add_sum_erase Finset.univ (fun b => Real.log (u b)) (Finset.mem_univ c)
      linarith
    have havg_ge : (-Real.log (u c) - ((d : ℝ) + ∑ i : Fin d, ζ i)) / ((q : ℝ) - 1) ≤ avg := by
      dsimp only [avg]; rw [hS_log]
      apply div_le_div_of_nonneg_right _ hqm1_pos.le
      linarith
    have hexp_ge : Real.exp (-Real.log (u c) / ((q : ℝ) - 1)) / xi ≤ Real.exp avg := by
      have hrew : Real.exp (-Real.log (u c) / ((q : ℝ) - 1)) / xi =
          Real.exp ((-Real.log (u c) - ((d : ℝ) + ∑ i : Fin d, ζ i)) / ((q : ℝ) - 1)) := by
        dsimp only [xi]
        rw [← Real.exp_sub]
        congr 1; ring
      rw [hrew]; exact Real.exp_le_exp.mpr havg_ge
    have hstep := mul_le_mul_of_nonneg_left hexp_ge hqm1_pos.le
    rw [← mul_div_assoc] at hstep
    exact le_trans hstep hjensen
  have hg_param : ∀ c : Fin q,
      let Ac := xi * Real.exp ((q : ℝ) / ((q : ℝ) - 1) * Real.log (u c))
      treeRec p c ≤ Ac / (((q : ℝ) - 1) + Ac) := by
    intro c Ac
    have hAc_pos : 0 < Ac := by positivity
    have hden_pos : 0 < ((q : ℝ) - 1) + Ac := by positivity
    unfold treeRec
    change u c / Z ≤ Ac / (((q : ℝ) - 1) + Ac)
    have hdenom_pos2 : 0 < u c + ((q : ℝ) - 1) * Real.exp (-Real.log (u c) / ((q : ℝ) - 1)) / xi :=
      add_pos (hu_pos c) (div_pos (mul_pos hqm1_pos (Real.exp_pos _)) hxi_pos)
    have hrew : Ac / (((q : ℝ) - 1) + Ac) =
        u c / (u c + ((q : ℝ) - 1) * Real.exp (-Real.log (u c) / ((q : ℝ) - 1)) / xi) := by
      have hfactor : Ac / u c = xi * Real.exp (Real.log (u c) / ((q : ℝ) - 1)) := by
        dsimp only [Ac]
        rw [mul_div_assoc]
        congr 1
        nth_rw 2 [← Real.exp_log (hu_pos c)]
        rw [← Real.exp_sub]
        congr 1; field_simp [hqm1_pos.ne']; ring
      have hinv_exp : Real.exp (-Real.log (u c) / ((q : ℝ) - 1)) =
          (Real.exp (Real.log (u c) / ((q : ℝ) - 1)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [div_eq_div_iff hden_pos.ne' hdenom_pos2.ne', hinv_exp]
      have hAc_eq : Ac = u c * (xi * Real.exp (Real.log (u c) / ((q : ℝ) - 1))) := by
        rw [← hfactor]; field_simp [(hu_pos c).ne']
      rw [hAc_eq]
      field_simp [(hu_pos c).ne', hxi_pos.ne', (Real.exp_pos _).ne']
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (hu_pos c).le hdenom_pos2 (hZ_lb c)
  have hg_le_mv : ∀ c : Fin q, treeRec p c ≤ mv := by
    intro c
    have h1 := hg_param c
    dsimp only at h1
    set Ac := xi * Real.exp ((q : ℝ) / ((q : ℝ) - 1) * Real.log (u c))
    have hAc_le : Ac ≤ xi := by
      have hlog_le : Real.log (u c) ≤ 0 := Real.log_nonpos (hu_pos c).le (hu_le1 c)
      have hprod_le : (q : ℝ) / ((q : ℝ) - 1) * Real.log (u c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le
      have hexp_le : Real.exp ((q : ℝ) / ((q : ℝ) - 1) * Real.log (u c)) ≤ 1 :=
        Real.exp_le_one_iff.mpr hprod_le
      nlinarith
    have hmv_eq : mv = xi / (((q : ℝ) - 1) + xi) := by
      dsimp only [mv, cv]; field_simp [hqm1_pos.ne']
    rw [hmv_eq]
    have hstep : Ac / (((q : ℝ) - 1) + Ac) ≤ xi / (((q : ℝ) - 1) + xi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 hstep
  have hg_ent : ∑ c : Fin q, -Real.log (1 - treeRec p c) ≤ 1 + zDef cv := by
    have hmv_lt1 : mv < 1 := by linarith
    have hcoeff : -Real.log (1 - mv) / mv = 1 + zDef cv := by
      unfold zDef
      have h1mv : 1 - mv = (1 + cv)⁻¹ := by
        dsimp only [mv]; field_simp [(by linarith : (1 + cv) ≠ 0)]; ring
      rw [h1mv, Real.log_inv, neg_neg]
      have hinv_mv : 1 / mv = 1 / cv + 1 := by
        dsimp only [mv]; field_simp [hcv_pos.ne', (by linarith : (1 + cv) ≠ 0)]
      rw [div_eq_mul_inv, ← one_div, hinv_mv]; ring
    have hterm : ∀ c : Fin q, -Real.log (1 - treeRec p c) ≤ (1 + zDef cv) * treeRec p c := by
      intro c; rw [← hcoeff]
      exact neg_log_one_sub_chord (hg_pos c).le (hg_le_mv c) hmv_lt1
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hterm c
    rw [← mul_sum, hg_sum, mul_one] at hsum
    exact hsum
  have hdiag : ∀ c : Fin q,
      treeRec p c * (∑ i : Fin d, p i c) / (1 - treeRec p c) ^ 2 ≤
      (xi * Real.exp (-1) / (q : ℝ)) * (1 + cv * Real.exp (-1) + cv ^ 2 * Real.exp (-2) / 2) := by
    intro c
    set s := ∑ i : Fin d, p i c
    have hs_nn : 0 ≤ s := sum_nonneg fun i _ => hp_lo i c
    have hlog_u : Real.log (u c) ≤ -s := by
      have h1 : Real.log (u c) = ∑ i : Fin d, Real.log (1 - p i c) :=
        Real.log_prod fun i _ => (by linarith [hp_hi i c] : 1 - p i c ≠ 0)
      rw [h1]
      have h2 : ∀ i : Fin d, Real.log (1 - p i c) ≤ -p i c := fun i => by
        have := Real.log_le_sub_one_of_pos (by linarith [hp_hi i c] : 0 < 1 - p i c)
        linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
      rw [sum_neg_distrib] at hsum
      exact hsum
    set Ac := xi * Real.exp ((q : ℝ) / ((q : ℝ) - 1) * Real.log (u c))
    set gub := Ac / (((q : ℝ) - 1) + Ac)
    have hAc_pos : 0 < Ac := by positivity
    have hg_le : treeRec p c ≤ gub := hg_param c
    have hg_lt1 : treeRec p c < 1 := lt_of_le_of_lt (hg_le_mv c) (by linarith)
    have hgub_lt1 : gub < 1 := by
      dsimp only [gub]; rw [div_lt_one (by positivity)]; linarith
    have hmono_g : treeRec p c / (1 - treeRec p c) ^ 2 ≤ gub / (1 - gub) ^ 2 := by
      have h1 : 0 < (1 - treeRec p c) ^ 2 := by nlinarith
      have h2 : 0 < (1 - gub) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ h1 h2]
      have hg_nn : 0 ≤ treeRec p c := (hg_pos c).le
      have hfac : gub * (1 - treeRec p c) ^ 2 - treeRec p c * (1 - gub) ^ 2 =
          (gub - treeRec p c) * (1 - treeRec p c * gub) := by ring
      have hprod_lt1 : treeRec p c * gub < 1 := by nlinarith
      nlinarith
    have hident : gub / (1 - gub) ^ 2 = Ac / ((q : ℝ) - 1) + (Ac / ((q : ℝ) - 1)) ^ 2 := by
      dsimp only [gub]
      have hd1 : ((q : ℝ) - 1) + Ac ≠ 0 := by positivity
      field_simp [hqm1_pos.ne', hd1]; ring
    set w := (q : ℝ) / ((q : ℝ) - 1) * s
    have hw_nn : 0 ≤ w := by positivity
    have hAc_le : Ac ≤ xi * Real.exp (-w) := by
      dsimp only [Ac, w]
      apply mul_le_mul_of_nonneg_left _ hxi_pos.le
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ (q : ℝ) / ((q : ℝ) - 1))
      linarith
    have hstep1 : treeRec p c * s / (1 - treeRec p c) ^ 2 ≤
        s * (Ac / ((q : ℝ) - 1) + (Ac / ((q : ℝ) - 1)) ^ 2) := by
      have hrew : treeRec p c * s / (1 - treeRec p c) ^ 2 = s * (treeRec p c / (1 - treeRec p c) ^ 2) := by ring
      rw [hrew, ← hident]
      exact mul_le_mul_of_nonneg_left hmono_g hs_nn
    have hstep2 : s * (Ac / ((q : ℝ) - 1) + (Ac / ((q : ℝ) - 1)) ^ 2) ≤
        (xi / (q : ℝ)) * (w * Real.exp (-w) + cv * w * Real.exp (-2 * w)) := by
      have h1 : Ac / ((q : ℝ) - 1) ≤ cv * Real.exp (-w) := by
        have hrew : cv * Real.exp (-w) = (xi * Real.exp (-w)) / ((q : ℝ) - 1) := by
          dsimp only [cv]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hAc_le hqm1_pos.le
      have h2 : (Ac / ((q : ℝ) - 1)) ^ 2 ≤ cv ^ 2 * Real.exp (-2 * w) := by
        have hsq : (Ac / ((q : ℝ) - 1)) ^ 2 ≤ (cv * Real.exp (-w)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hAc_pos.le hqm1_pos.le) h1 2
        have heq : (cv * Real.exp (-w)) ^ 2 = cv ^ 2 * Real.exp (-2 * w) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hs_nn
      have hrhs : s * (cv * Real.exp (-w) + cv ^ 2 * Real.exp (-2 * w)) =
          (xi / (q : ℝ)) * (w * Real.exp (-w) + cv * w * Real.exp (-2 * w)) := by
        dsimp only [cv, w]; field_simp [hq_pos.ne', hqm1_pos.ne']
      linarith
    have hstep3 := mul_le_mul_of_nonneg_left (exp_joint_bound hw_nn hcv_pos.le)
      (by positivity : 0 ≤ xi / (q : ℝ))
    have hrhs_eq : xi / (q : ℝ) * (Real.exp (-1) * (1 + cv * Real.exp (-1) + cv ^ 2 * Real.exp (-2) / 2)) =
        (xi * Real.exp (-1) / (q : ℝ)) * (1 + cv * Real.exp (-1) + cv ^ 2 * Real.exp (-2) / 2) := by ring
    linarith
  exact ⟨hg_pos, hg_sum, hg_le_mv, hmv_le, hg_ent, hdiag⟩

/-! ## Section 5: Full Pointwise Weighted Riemannian Jacobian Contraction -/

/-- Exact Riemannian Jacobian action `(J_i^{Riem} x_i)_a` in `z_c = √(p_c)` coordinates
with metric density `2 / (1 - z_c²)`. Smooth up to `p_i(c) = 0`. -/
noncomputable def riemJacAction {d q : ℕ} (p : Fin d → Fin q → ℝ) (x : Fin d → Fin q → ℝ)
    (a : Fin q) : ℝ :=
  -(1 / (1 - treeRec p a)) * ∑ b : Fin q,
    ((if a = b then (1 : ℝ) else 0) - Real.sqrt (treeRec p a * treeRec p b)) *
      (Real.sqrt (treeRec p b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b)

/-- **Theorem 1 (Full Pointwise Weighted Riemannian Jacobian Contraction at `q ≥ Δ + 1`):**
For EVERY `d ≥ 1`, EVERY `q ≥ d + 2`, EVERY child entropy-deficit parameters `ζ_i ∈ [0, 2 log 2 - 1]`,
EVERY child subdistributions `p_i` satisfying `0 ≤ p_i(c) < 1` and `∑_c (-log(1 - p_i(c))) ≤ 1 + ζ_i`,
and EVERY tangent vectors `x_i ∈ ℝ^q`, with vertex weights `w_i = (1 - ζ_i)^{-1/2}` and
`w_v = (1 - zDef(c_v))^{-1/2}`, the weighted Riemannian Jacobian contracts by `1 - 1 / (10 * q)`:
`w_v² ‖∑_i J_i^{Riem} x_i‖₂² ≤ (1 - 1 / (10 * q)) * M`,
whenever `w_i² ‖x_i‖₂² ≤ M` for all `i : Fin d`. -/
theorem tree_jacobian_contraction {d q : ℕ} (hd : 1 ≤ d) (hq : d + 2 ≤ q)
    (ζ : Fin d → ℝ) (hζ_lo : ∀ i, 0 ≤ ζ i) (hζ_hi : ∀ i, ζ i ≤ 2 * Real.log 2 - 1)
    (p : Fin d → Fin q → ℝ)
    (hp_lo : ∀ i c, 0 ≤ p i c) (hp_hi : ∀ i c, p i c < 1)
    (hp_ent : ∀ i, ∑ c : Fin q, -Real.log (1 - p i c) ≤ 1 + ζ i)
    (x : Fin d → Fin q → ℝ) (M : ℝ)
    (hM : ∀ i : Fin d, (1 / (1 - ζ i)) * (∑ b : Fin q, x i b ^ 2) ≤ M) :
    let xi := Real.exp (((d : ℝ) + ∑ i : Fin d, ζ i) / ((q : ℝ) - 1))
    let cv := xi / ((q : ℝ) - 1)
    (1 / (1 - zDef cv)) * (∑ a : Fin q, riemJacAction p x a ^ 2) ≤
      (1 - 1 / (10 * (q : ℝ))) * M := by
  intro xi cv
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcv_pos : 0 < cv := div_pos (Real.exp_pos _) hqm1_pos
  have hcv_le1 : cv ≤ 1 := cv_le_one hd hq ζ hζ_hi
  have h1mzv_pos : 0 < 1 - zDef cv := by
    have := one_sub_zDef_ge_exp_neg_half hcv_pos hcv_le1
    linarith [Real.exp_pos (-cv / 2)]
  have h1mζ_pos : ∀ i, 0 < 1 - ζ i := fun i => by linarith [hζ_hi i, zmax_le_99_div_256]
  have hM_nn : 0 ≤ M := by
    obtain ⟨i0⟩ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact le_trans (mul_nonneg (one_div_nonneg.mpr (h1mζ_pos i0).le)
      (sum_nonneg fun b _ => sq_nonneg (x i0 b))) (hM i0)
  obtain ⟨hg_pos, hg_sum, hg_le_mv, hmv_le, _, hdiag⟩ :=
    sharpened_marginal_and_diag_bound hd hq ζ hζ_lo hζ_hi p hp_lo hp_hi hp_ent
  set g := treeRec p
  set mv := cv / (1 + cv)
  let uVec : Fin q → ℝ := fun a => Real.sqrt (g a) / (1 - g a)
  let vVec : Fin q → ℝ := fun a => Real.sqrt (g a) * (1 - g a)
  let zVec : Fin q → ℝ := fun b =>
    (Real.sqrt (g b) / (1 - g b)) * (∑ i : Fin d, Real.sqrt (p i b) * x i b)
  have huv : ∑ a : Fin q, uVec a * vVec a = 1 := by
    have hpt : ∀ a, uVec a * vVec a = g a := fun a => by
      dsimp only [uVec, vVec]
      have h1mg : 1 - g a ≠ 0 := by linarith [hg_le_mv a]
      field_simp [h1mg]
      exact Real.sq_sqrt (hg_pos a).le
    simp_rw [hpt]; exact hg_sum
  have hjac_rew : ∀ a : Fin q,
      riemJacAction p x a = -(zVec a - uVec a * ∑ b : Fin q, vVec b * zVec b) := by
    intro a
    unfold riemJacAction
    have hsplit : ∑ b : Fin q, ((if a = b then (1 : ℝ) else 0) - Real.sqrt (g a * g b)) *
        (Real.sqrt (g b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b) =
        Real.sqrt (g a) * (∑ i : Fin d, Real.sqrt (p i a) * x i a) -
        Real.sqrt (g a) * ∑ b : Fin q, Real.sqrt (g b) *
          (Real.sqrt (g b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b) := by
      have h1 : ∀ b : Fin q, ((if a = b then (1 : ℝ) else 0) - Real.sqrt (g a * g b)) *
          (Real.sqrt (g b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b) =
          (if a = b then Real.sqrt (g b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b else 0) -
          Real.sqrt (g a) * (Real.sqrt (g b) * (Real.sqrt (g b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b)) := by
        intro b
        rw [Real.sqrt_mul (hg_pos a).le]
        split_ifs <;> ring
      simp_rw [h1, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    have hvz : ∀ b : Fin q, vVec b * zVec b =
        Real.sqrt (g b) * (Real.sqrt (g b) * ∑ i : Fin d, Real.sqrt (p i b) * x i b) := by
      intro b
      dsimp only [vVec, zVec]
      have h1mgb : 1 - g b ≠ 0 := by linarith [hg_le_mv b]
      field_simp [h1mgb]
    simp_rw [hvz]
    change -(1 / (1 - g a)) * _ = _
    rw [hsplit]
    dsimp only [zVec, uVec]
    ring
  have hobl : ∑ a : Fin q, riemJacAction p x a ^ 2 ≤
      (∑ a : Fin q, uVec a ^ 2) * (∑ a : Fin q, vVec a ^ 2) * (∑ b : Fin q, zVec b ^ 2) := by
    have hsq : ∀ a, riemJacAction p x a ^ 2 = (zVec a - uVec a * ∑ b : Fin q, vVec b * zVec b) ^ 2 := by
      intro a; rw [hjac_rew a, neg_sq]
    simp_rw [hsq]
    exact oblique_proj_norm_sq uVec vVec zVec huv
  have hkant : (∑ a : Fin q, uVec a ^ 2) * (∑ a : Fin q, vVec a ^ 2) ≤
      1 + cv ^ 2 * (2 + cv) ^ 2 / (4 * (1 + cv) ^ 2) := by
    let X : Fin q → ℝ := fun a => (1 - g a) ^ 2
    have hb_pos : 0 < (1 - mv) ^ 2 := by nlinarith
    have hX_lo : ∀ a, (1 - mv) ^ 2 ≤ X a := fun a => by
      dsimp only [X]; have := hg_le_mv a; nlinarith
    have hX_hi : ∀ a, X a ≤ 1 := fun a => by
      dsimp only [X]; have := (hg_pos a).le; have := hg_le_mv a; nlinarith
    have hk := kantorovich_ineq g X 1 ((1 - mv) ^ 2) hb_pos (fun a => (hg_pos a).le) hg_sum hX_lo hX_hi
    have hu_eq : ∑ a : Fin q, uVec a ^ 2 = ∑ a : Fin q, g a / X a := by
      congr 1; ext a; dsimp only [uVec, X]
      rw [div_pow, Real.sq_sqrt (hg_pos a).le]
    have hv_eq : ∑ a : Fin q, vVec a ^ 2 = ∑ a : Fin q, g a * X a := by
      congr 1; ext a; dsimp only [vVec, X]
      rw [mul_pow, Real.sq_sqrt (hg_pos a).le]
    rw [hu_eq, hv_eq, mul_comm]
    have hrhs_eq : (1 + (1 - mv) ^ 2) ^ 2 / (4 * 1 * (1 - mv) ^ 2) =
        1 + cv ^ 2 * (2 + cv) ^ 2 / (4 * (1 + cv) ^ 2) := by
      dsimp only [mv]
      have h1cv : 1 + cv ≠ 0 := by linarith
      field_simp [h1cv]; ring
    linarith
  set Ddiag := (xi * Real.exp (-1) / (q : ℝ)) * (1 + cv * Real.exp (-1) + cv ^ 2 * Real.exp (-2) / 2)
  have hz_le : ∑ b : Fin q, zVec b ^ 2 ≤ Ddiag * ∑ i : Fin d, ∑ b : Fin q, x i b ^ 2 := by
    have hpt : ∀ b : Fin q, zVec b ^ 2 ≤ Ddiag * ∑ i : Fin d, x i b ^ 2 := by
      intro b
      dsimp only [zVec]
      rw [mul_pow, div_pow, Real.sq_sqrt (hg_pos b).le]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (fun i : Fin d => Real.sqrt (p i b)) (fun i : Fin d => x i b)
      have hsq_p : ∑ i : Fin d, Real.sqrt (p i b) ^ 2 = ∑ i : Fin d, p i b := by
        congr 1; ext i; exact Real.sq_sqrt (hp_lo i b)
      rw [hsq_p] at hcs
      have hcoef : 0 ≤ g b / (1 - g b) ^ 2 := by
        have : 0 < (1 - g b) ^ 2 := by nlinarith [hg_le_mv b]
        exact div_nonneg (hg_pos b).le this.le
      have h1 := mul_le_mul_of_nonneg_left hcs hcoef
      have hrew : g b / (1 - g b) ^ 2 * ((∑ i : Fin d, p i b) * ∑ i : Fin d, x i b ^ 2) =
          (g b * (∑ i : Fin d, p i b) / (1 - g b) ^ 2) * ∑ i : Fin d, x i b ^ 2 := by ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right (hdiag b)
        (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (x i b))
      exact le_trans h1 h2
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ => hpt b
    rw [← mul_sum, Finset.sum_comm] at hsum
    exact hsum
  have hx_le : ∑ i : Fin d, ∑ b : Fin q, x i b ^ 2 ≤ (∑ i : Fin d, (1 - ζ i)) * M := by
    have hpt : ∀ i : Fin d, ∑ b : Fin q, x i b ^ 2 ≤ (1 - ζ i) * M := by
      intro i
      have hi := hM i
      have h1 := mul_le_mul_of_nonneg_left hi (h1mζ_pos i).le
      rw [← mul_assoc, mul_one_div_cancel (h1mζ_pos i).ne', one_mul] at h1
      exact h1
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    rw [← sum_mul] at hsum
    exact hsum
  set y := (∑ i : Fin d, ζ i) / (d : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (sum_nonneg fun i _ => hζ_lo i) hd_pos.le
  have hy1 : y ≤ 2 * Real.log 2 - 1 := by
    dsimp only [y]; rw [div_le_iff₀ hd_pos]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hζ_hi i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hsum_ζ : ∑ i : Fin d, ζ i = (d : ℝ) * y := by
    dsimp only [y]; field_simp [hd_pos.ne']
  have hsum_1mζ : ∑ i : Fin d, (1 - ζ i) = (d : ℝ) * (1 - y) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_ζ]
    ring
  have hPhi_eq : (1 / (1 - zDef cv)) *
      (1 + cv ^ 2 * (2 + cv) ^ 2 / (4 * (1 + cv) ^ 2)) *
      Ddiag * (∑ i : Fin d, (1 - ζ i)) = PhiDef d q y := by
    unfold PhiDef HDef
    rw [hsum_1mζ]
    have hxi_eq : xi = Real.exp (((d : ℝ) + (d : ℝ) * y) / ((q : ℝ) - 1)) := by
      dsimp only [xi]; rw [hsum_ζ]
    have hcv_eq : cv = Real.exp (((d : ℝ) + (d : ℝ) * y) / ((q : ℝ) - 1)) / ((q : ℝ) - 1) := by
      dsimp only [cv]; rw [hxi_eq]
    dsimp only [Ddiag]
    rw [← hcv_eq, ← hxi_eq]
    ring
  have hDdiag_nn : 0 ≤ Ddiag := by positivity
  have hz_le2 : ∑ b : Fin q, zVec b ^ 2 ≤ Ddiag * ((∑ i : Fin d, (1 - ζ i)) * M) :=
    le_trans hz_le (mul_le_mul_of_nonneg_left hx_le hDdiag_nn)
  have hstep_all : (1 / (1 - zDef cv)) * (∑ a : Fin q, riemJacAction p x a ^ 2) ≤
      PhiDef d q y * M := by
    have h1 := mul_le_mul hkant hz_le2 (sum_nonneg fun b _ => sq_nonneg (zVec b)) (by positivity)
    have h2 := le_trans hobl h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (1 - zDef cv))
    rw [← hPhi_eq]
    linarith
  have hmaster := master_scalar_contraction hd hq hy0 hy1
  exact le_trans hstep_all (mul_le_mul_of_nonneg_right hmaster hM_nn)

/-! ## Section 6: Exact Matching Lower Bound (`q_*^{tree}(Δ) ≥ Δ + 1`) -/

/-- A proper `Δ`-coloring of a leaf-pinned path `v_0 - v_1 - ... - v_r`, where each vertex `v_i`
(`1 ≤ i ≤ r`) has `Δ - 2` pinned leaves forbidding colors `{2, ..., Δ - 1}`, is equivalent to
a proper `{0, 1}`-coloring of the path `Fin (r + 1)` with `c 0` fixed. -/
def isValidLeafPinnedPath (r : ℕ) (c : Fin (r + 1) → ℕ) : Prop :=
  (∀ i : Fin (r + 1), c i < 2) ∧
  (∀ (i : ℕ) (hi : i < r), c ⟨i, by omega⟩ ≠ c ⟨i + 1, by omega⟩)

/-- Canonical alternating coloring starting at `b ∈ {0, 1}`: `c(i) = (b + i) % 2`. -/
def altColor (b : ℕ) (r : ℕ) (i : Fin (r + 1)) : ℕ := (b + i.1) % 2

/-- **Sharpness Witness (`q_*^{tree}(Δ) ≥ Δ + 1` for all `Δ ≥ 2`):**
At `q = Δ`, for EVERY distance `r ≥ 1`, both pinnings `c(0) = 0` and `c(0) = 1` on the
leaf-pinned path (a tree of maximum degree `Δ`) are extendible, have UNIQUE proper extensions,
and force OPPOSITE colors at vertex `r` (so total-variation distance equals `1` at every distance `r`). -/
theorem leaf_pinned_path_sharpness (r : ℕ) (b : ℕ) (hb : b < 2) :
    isValidLeafPinnedPath r (altColor b r) ∧
    altColor b r ⟨0, Nat.zero_lt_succ r⟩ = b ∧
    (∀ c : Fin (r + 1) → ℕ, isValidLeafPinnedPath r c →
      c ⟨0, Nat.zero_lt_succ r⟩ = b → c = altColor b r) ∧
    altColor 0 r ⟨r, Nat.lt_succ_self r⟩ ≠ altColor 1 r ⟨r, Nat.lt_succ_self r⟩ := by
  refine ⟨⟨fun i => Nat.mod_lt _ (by norm_num), fun i hi => by
    unfold altColor; dsimp only; omega⟩, ?_, ?_, ?_⟩
  · unfold altColor; dsimp only; omega
  · intro c ⟨hc2, hadj⟩ hc0
    ext ⟨k, hk⟩
    induction k with
    | zero =>
      unfold altColor; dsimp only; omega
    | succ k ih =>
      have hk_lt : k < r := by omega
      have hprev := ih (by omega)
      have hne := hadj k hk_lt
      have hck := hc2 ⟨k + 1, hk⟩
      unfold altColor at hprev ⊢
      dsimp only at hprev ⊢
      omega
  · unfold altColor; dsimp only; omega

/-! ## Section 7: End-to-End Strong Spatial Mixing on All Finite Trees at `q ≥ Δ + 1` -/

/-- A finite rooted tree where each node has `d : ℕ` ordered children. -/
inductive FinTree : Type
  | node (d : ℕ) (children : Fin d → FinTree) : FinTree

/-- Every non-root vertex of a tree of maximum degree `Δ` has at most `Δ - 1` children. -/
def FinTree.nonRootBranchBound (b : ℕ) : FinTree → Prop
  | .node d ch => d ≤ b ∧ ∀ i : Fin d, (ch i).nonRootBranchBound b

/-- A finite rooted tree has maximum degree at most `Δ`: the root has at most `Δ` children,
and every descendant has at most `Δ - 1` children (plus its `1` parent edge). -/
def FinTree.degBound (Δ : ℕ) : FinTree → Prop
  | .node d ch => d ≤ Δ ∧ ∀ i : Fin d, (ch i).nonRootBranchBound (Δ - 1)

/-- A partial vertex pinning `τ` of a finite rooted tree `T` using colors in `Fin q`:
`some c` pins a vertex to color `c`, while `none` leaves it unpinned. -/
inductive Pinning (q : ℕ) : FinTree → Type
  | pin (d : ℕ) (ch : Fin d → FinTree) (c : Option (Fin q))
      (sub : ∀ i : Fin d, Pinning q (ch i)) : Pinning q (.node d ch)

/-- Root pin (`some c` if pinned to `c`, `none` if unpinned). -/
def rootPin {q : ℕ} : ∀ {T : FinTree}, Pinning q T → Option (Fin q)
  | .node _ _, .pin _ _ c _ => c

/-- Two pinnings `τ₁, τ₂` agree at all vertices of graph distance `< r` from the root. -/
def AgreeBelow {q : ℕ} : ℕ → ∀ {T : FinTree}, Pinning q T → Pinning q T → Prop
  | 0, _, _, _ => True
  | r + 1, .node _ _, .pin _ _ c₁ sub₁, .pin _ _ c₂ sub₂ =>
      c₁ = c₂ ∧ ∀ i, AgreeBelow r (sub₁ i) (sub₂ i)

/-- Exact count of proper `q`-colorings of `T` extending `τ` with root colored `c`. -/
noncomputable def subtreeWeight {q : ℕ} : ∀ {T : FinTree}, Pinning q T → Fin q → ℝ
  | .node d _, .pin _ _ (some c₀) sub, c =>
      if c = c₀ then ∏ i : Fin d, ∑ b : Fin q, (if b = c then 0 else subtreeWeight (sub i) b)
      else 0
  | .node d _, .pin _ _ none sub, c =>
      ∏ i : Fin d, ∑ b : Fin q, (if b = c then 0 else subtreeWeight (sub i) b)

/-- Total partition function `Z(T, τ)`: total number of proper `q`-colorings of `T` extending `τ`. -/
noncomputable def treeZ {q : ℕ} {T : FinTree} (τ : Pinning q T) : ℝ :=
  ∑ c : Fin q, subtreeWeight τ c

/-- Exact Gibbs root marginal probability `μ_{T, root}^τ(c)` for an extendible pinning `τ`. -/
noncomputable def treeMarg {q : ℕ} {T : FinTree} (τ : Pinning q T) (c : Fin q) : ℝ :=
  subtreeWeight τ c / treeZ τ

private lemma subtreeWeight_nonneg {q : ℕ} :
    ∀ {T : FinTree} (τ : Pinning q T) (c : Fin q), 0 ≤ subtreeWeight τ c
  | .node d _, .pin _ _ (some c₀) sub, c => by
      simp only [subtreeWeight]
      split_ifs
      · exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact le_rfl
          · exact subtreeWeight_nonneg (sub i) b
      · exact le_rfl
  | .node d _, .pin _ _ none sub, c => by
      simp only [subtreeWeight]
      exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact le_rfl
        · exact subtreeWeight_nonneg (sub i) b

private lemma treeZ_nonneg {q : ℕ} {T : FinTree} (τ : Pinning q T) : 0 ≤ treeZ τ :=
  Finset.sum_nonneg fun c _ => subtreeWeight_nonneg τ c

private lemma treeZ_child_pos {q : ℕ} {d : ℕ} {ch : Fin d → FinTree}
    {c₀ : Option (Fin q)} {sub : ∀ i : Fin d, Pinning q (ch i)}
    (hZ : 0 < treeZ (.pin d ch c₀ sub)) (i : Fin d) :
    0 < treeZ (sub i) := by
  by_contra hle
  have h0 : treeZ (sub i) = 0 := le_antisymm (le_of_not_gt hle) (treeZ_nonneg (sub i))
  have hall0 : ∀ b : Fin q, subtreeWeight (sub i) b = 0 := by
    intro b
    have hle_sum : subtreeWeight (sub i) b ≤ treeZ (sub i) :=
      Finset.single_le_sum (fun x _ => subtreeWeight_nonneg (sub i) x) (Finset.mem_univ b)
    linarith [subtreeWeight_nonneg (sub i) b]
  have hwt0 : ∀ c : Fin q, subtreeWeight (.pin d ch c₀ sub) c = 0 := by
    intro c
    cases c₀ with
    | some a =>
      simp only [subtreeWeight]
      split_ifs
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        apply Finset.sum_eq_zero; intro b _
        split_ifs <;> simp [hall0 b]
      · rfl
    | none =>
      simp only [subtreeWeight]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.sum_eq_zero; intro b _
      split_ifs <;> simp [hall0 b]
  have hZ0 : treeZ (.pin d ch c₀ sub) = 0 := Finset.sum_eq_zero fun c _ => hwt0 c
  linarith

private lemma treeMarg_pinned {q : ℕ} {d : ℕ} {ch : Fin d → FinTree}
    {c₀ : Fin q} {sub : ∀ i : Fin d, Pinning q (ch i)}
    (hZ : 0 < treeZ (.pin d ch (some c₀) sub)) (c : Fin q) :
    treeMarg (.pin d ch (some c₀) sub) c = if c = c₀ then 1 else 0 := by
  unfold treeMarg treeZ
  have hsum : ∑ b : Fin q, subtreeWeight (.pin d ch (some c₀) sub) b =
      subtreeWeight (.pin d ch (some c₀) sub) c₀ := by
    rw [Finset.sum_eq_single c₀]
    · intro b _ hne
      unfold subtreeWeight; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  rw [hsum]
  split_ifs with h
  · subst h
    have hpos : 0 < subtreeWeight (.pin d ch (some c) sub) c := by
      unfold treeZ at hZ; rwa [hsum] at hZ
    exact div_self hpos.ne'
  · unfold subtreeWeight; simp [h]

private lemma treeMarg_eq_of_rootPin_some {q : ℕ} {T : FinTree} {τ : Pinning q T} {a : Fin q}
    (hZ : 0 < treeZ τ) (hpin : rootPin τ = some a) (c : Fin q) :
    treeMarg τ c = if c = a then 1 else 0 := by
  cases τ with
  | pin d ch c₀ sub =>
    have hc : c₀ = some a := hpin
    subst hc
    exact treeMarg_pinned hZ c

private lemma rootPin_eq_of_agreeBelow_succ {q : ℕ} {L : ℕ} {T : FinTree} {τ₁ τ₂ : Pinning q T}
    (h : AgreeBelow (L + 1) τ₁ τ₂) : rootPin τ₁ = rootPin τ₂ := by
  cases τ₁; cases τ₂; exact h.1

private lemma treeMarg_unpinned_eq_treeRec {q : ℕ} {d : ℕ} {ch : Fin d → FinTree}
    {sub : ∀ i : Fin d, Pinning q (ch i)}
    (hZ : 0 < treeZ (.pin d ch none sub)) (c : Fin q) :
    treeMarg (.pin d ch none sub) c = treeRec (fun i => treeMarg (sub i)) c := by
  have hZi : ∀ i : Fin d, 0 < treeZ (sub i) := fun i => treeZ_child_pos hZ i
  have hfactor : ∀ (a : Fin q),
      subtreeWeight (.pin d ch none sub) a =
        (∏ i : Fin d, treeZ (sub i)) * ∏ i : Fin d, (1 - treeMarg (sub i) a) := by
    intro a
    simp only [subtreeWeight]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsum_ne : ∑ b : Fin q, (if b = a then (0 : ℝ) else subtreeWeight (sub i) b) =
        treeZ (sub i) - subtreeWeight (sub i) a := by
      have h1 : ∀ b : Fin q, (if b = a then (0 : ℝ) else subtreeWeight (sub i) b) =
          subtreeWeight (sub i) b - (if b = a then subtreeWeight (sub i) b else 0) := by
        intro b; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [hsum_ne]
    unfold treeMarg
    field_simp [(hZi i).ne']
  unfold treeMarg treeZ treeRec
  simp_rw [hfactor]
  rw [← Finset.mul_sum]
  have hP_pos : 0 < ∏ i : Fin d, treeZ (sub i) := Finset.prod_pos fun i _ => hZi i
  exact mul_div_mul_left _ _ hP_pos.ne'

private lemma treeMarg_nonneg {q : ℕ} {T : FinTree} {τ : Pinning q T}
    (hZ : 0 < treeZ τ) (c : Fin q) : 0 ≤ treeMarg τ c :=
  div_nonneg (subtreeWeight_nonneg τ c) hZ.le

private lemma treeMarg_sum_one {q : ℕ} {T : FinTree} {τ : Pinning q T}
    (hZ : 0 < treeZ τ) : ∑ c : Fin q, treeMarg τ c = 1 := by
  unfold treeMarg
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

/-- Convexity of `x ↦ -log(1 - x)` on `[0, 1)` proved directly from `log t ≤ t - 1`. -/
private lemma neg_log_one_sub_convex {a b lam : ℝ}
    (ha1 : a < 1) (hb1 : b < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    -Real.log (1 - ((1 - lam) * a + lam * b)) ≤
      (1 - lam) * (-Real.log (1 - a)) + lam * (-Real.log (1 - b)) := by
  set c := (1 - lam) * a + lam * b
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1c_eq : 1 - c = (1 - lam) * (1 - a) + lam * (1 - b) := by dsimp only [c]; ring
  have h1c : 0 < 1 - c := by
    rw [h1c_eq]
    have hmin : 0 < min (1 - a) (1 - b) := lt_min h1a h1b
    nlinarith [min_le_left (1 - a) (1 - b), min_le_right (1 - a) (1 - b)]
  have hA := Real.log_le_sub_one_of_pos (div_pos h1a h1c)
  have hB := Real.log_le_sub_one_of_pos (div_pos h1b h1c)
  rw [Real.log_div h1a.ne' h1c.ne'] at hA
  rw [Real.log_div h1b.ne' h1c.ne'] at hB
  have hmulA := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 - lam)
  have hmulB := mul_le_mul_of_nonneg_left hB hl0
  have hrhs : (1 - lam) * ((1 - a) / (1 - c) - 1) + lam * ((1 - b) / (1 - c) - 1) = 0 := by
    field_simp [h1c.ne']; linarith
  linarith

/-- Available-color count bound: removing colors pinned by `k = d - |U|` pinned children
leaves at least `q - (d - |U|)` available colors. -/
private lemma card_availColors_ge {q d : ℕ} (pin : Fin d → Option (Fin q)) :
    let U := Finset.univ.filter fun i : Fin d => pin i = none
    let F := Finset.univ.filter fun c : Fin q => ∀ i : Fin d, pin i ≠ some c
    q + U.card ≤ F.card + d := by
  intro U F
  let bad : Finset (Fin q) := Finset.univ.filter fun c : Fin q => ∃ i : Fin d, pin i = some c
  have hdisj : Disjoint F bad := by
    rw [Finset.disjoint_filter]; intro c _ h1 ⟨i, hi⟩; exact h1 i hi
  have hunion : F ∪ bad = Finset.univ := by
    ext c; simp only [F, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∃ i : Fin d, pin i = some c
    · exact Or.inr h
    · push Not at h; exact Or.inl h
  have hF_bad : F.card + bad.card = q := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let Uc := Finset.univ.filter fun i : Fin d => pin i ≠ none
  have hU_Uc : U.card + Uc.card = d := by
    have hd : Disjoint U Uc := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    have hu : U ∪ Uc = Finset.univ := by
      ext i; simp only [U, Uc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  let g : Fin d → Finset (Fin q) := fun i => match pin i with | some a => {a} | none => ∅
  have hbad_sub : bad ⊆ Uc.biUnion g := by
    intro c hc
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨i, hi⟩ := hc
    rw [Finset.mem_biUnion]
    refine ⟨i, ?_, ?_⟩
    · simp [Uc, hi]
    · simp [g, hi]
  have hbad_le : bad.card ≤ Uc.card := by
    have hstep1 : bad.card ≤ (Uc.biUnion g).card := Finset.card_le_card hbad_sub
    have hstep2 : (Uc.biUnion g).card ≤ ∑ i ∈ Uc, (g i).card := Finset.card_biUnion_le
    have hstep3 : ∑ i ∈ Uc, (g i).card ≤ ∑ _i ∈ Uc, 1 :=
      Finset.sum_le_sum fun i _ => by dsimp only [g]; cases pin i <;> simp
    have hstep4 : ∑ _i ∈ Uc, 1 = Uc.card := by simp
    omega
  omega

/-- Uniform distribution on `q' ≥ 2` available colors satisfies the entropy-deficit bound `≤ 2 log 2`. -/
private lemma uniform_ent_bound {q' : ℕ} (hq2 : 2 ≤ q') :
    (q' : ℝ) * (-Real.log (1 - 1 / (q' : ℝ))) ≤ 2 * Real.log 2 := by
  have hqR : (2 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q' : ℝ) := by linarith
  have hle_half : 1 / (q' : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hqR
  have hch := neg_log_one_sub_chord (x := 1 / (q' : ℝ)) (m := 1 / 2)
    (by positivity) hle_half (by norm_num)
  have hcoeff : -Real.log (1 - 1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * Real.log 2 := by
    have h1 : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.log_inv, neg_neg]; ring
  rw [hcoeff] at hch
  have hmul := mul_le_mul_of_nonneg_left hch hq_pos.le
  have hrhs : (q' : ℝ) * (2 * Real.log 2 * (1 / (q' : ℝ))) = 2 * Real.log 2 := by
    field_simp [hq_pos.ne']
  linarith

/-- Reduced `treeRec` reduction lemma: when pinned children forbid `Fᶜ` and unpinned children `U`
have marginals in `[0, 1)`, `treeRec` vanishes outside `F` and matches `treeRec` restricted to
`Fin |U|` and `Fin |F|`. -/
private lemma treeRec_restrict {q d : ℕ} (pin : Fin d → Option (Fin q))
    (p : Fin d → Fin q → ℝ)
    (hp_pin : ∀ i a, pin i = some a → ∀ c : Fin q, p i c = if c = a then 1 else 0)
    (hp_unpin_lt1 : ∀ i, pin i = none → ∀ c : Fin q, (∀ j, pin j ≠ some c) → p i c < 1)
    (hF_ne : (Finset.univ.filter fun c : Fin q => ∀ i : Fin d, pin i ≠ some c).Nonempty) :
    let U := Finset.univ.filter fun i : Fin d => pin i = none
    let F := Finset.univ.filter fun c : Fin q => ∀ i : Fin d, pin i ≠ some c
    let eU : Fin U.card ≃ {i : Fin d // i ∈ U} := U.equivFin.symm
    let eF : Fin F.card ≃ {c : Fin q // c ∈ F} := F.equivFin.symm
    let p' : Fin U.card → Fin F.card → ℝ := fun j b => p (eU j).1 (eF b).1
    (∀ c, c ∉ F → ∏ i : Fin d, (1 - p i c) = 0) ∧
    (∀ c ∈ F, ∏ i : Fin d, (1 - p i c) = ∏ i ∈ U, (1 - p i c)) ∧
    (∀ c, c ∉ F → treeRec p c = 0) ∧
    (∀ b : Fin F.card, treeRec p (eF b).1 = treeRec p' b) ∧
    (0 < ∑ c : Fin q, ∏ i : Fin d, (1 - p i c)) := by
  intro U F eU eF p'
  have hprod_out : ∀ c, c ∉ F → ∏ i : Fin d, (1 - p i c) = 0 := by
    intro c hc
    have hex : ∃ i : Fin d, pin i = some c := by
      by_contra h; push Not at h
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hp_pin i c hi c]; simp
  have hprod_in : ∀ c ∈ F, ∏ i : Fin d, (1 - p i c) = ∏ i ∈ U, (1 - p i c) := by
    intro c hc
    have hc_ok : ∀ i : Fin d, pin i ≠ some c := (Finset.mem_filter.mp hc).2
    symm
    apply Finset.prod_subset (Finset.subset_univ U)
    intro i _ hiU
    have hne_none : pin i ≠ none := fun h => hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    cases hpi : pin i with
    | none => exact absurd hpi hne_none
    | some a =>
      have hne : c ≠ a := fun h => hc_ok i (h ▸ hpi)
      rw [hp_pin i a hpi c]; simp [hne]
  have hprod_pos : ∀ c ∈ F, 0 < ∏ i : Fin d, (1 - p i c) := by
    intro c hc
    rw [hprod_in c hc]
    apply Finset.prod_pos; intro i hi
    have hpin_i : pin i = none := (Finset.mem_filter.mp hi).2
    have hlt := hp_unpin_lt1 i hpin_i c (Finset.mem_filter.mp hc).2
    linarith
  have hZ_eq : ∑ c : Fin q, ∏ i : Fin d, (1 - p i c) = ∑ c ∈ F, ∏ i ∈ U, (1 - p i c) := by
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun c _ hc => hprod_out c hc)]
    exact Finset.sum_congr rfl fun c hc => hprod_in c hc
  have hZ_pos : 0 < ∑ c : Fin q, ∏ i : Fin d, (1 - p i c) := by
    rw [← Finset.sum_subset (Finset.subset_univ F) (fun c _ hc => hprod_out c hc)]
    exact Finset.sum_pos hprod_pos hF_ne
  have hprod_eU : ∀ c ∈ F, ∏ i ∈ U, (1 - p i c) = ∏ j : Fin U.card, (1 - p (eU j).1 c) := by
    intro c _
    rw [← Finset.prod_coe_sort U (fun i => 1 - p i c)]
    exact (Equiv.prod_comp eU (fun x : {i : Fin d // i ∈ U} => 1 - p x.1 c)).symm
  have hZ_eF : ∑ c ∈ F, ∏ i ∈ U, (1 - p i c) =
      ∑ b : Fin F.card, ∏ j : Fin U.card, (1 - p' j b) := by
    rw [Finset.sum_congr rfl hprod_eU]
    rw [← Finset.sum_coe_sort F (fun c => ∏ j : Fin U.card, (1 - p (eU j).1 c))]
    exact (Equiv.sum_comp eF (fun y : {c : Fin q // c ∈ F} => ∏ j : Fin U.card, (1 - p (eU j).1 y.1))).symm
  refine ⟨hprod_out, hprod_in, ?_, ?_, hZ_pos⟩
  · intro c hc; unfold treeRec; rw [hprod_out c hc, zero_div]
  · intro b
    unfold treeRec
    rw [hprod_in (eF b).1 (eF b).2, hprod_eU (eF b).1 (eF b).2, hZ_eq, hZ_eF]

/-- Helper: reindexing a sum over `Fin q` when terms vanish outside `F`. -/
private lemma sum_fin_eq_sum_filter_equiv {q : ℕ} (F : Finset (Fin q)) (f : Fin q → ℝ)
    (hout : ∀ c, c ∉ F → f c = 0) :
    let eF : Fin F.card ≃ {c : Fin q // c ∈ F} := F.equivFin.symm
    ∑ c : Fin q, f c = ∑ b : Fin F.card, f (eF b).1 := by
  intro eF
  rw [← Finset.sum_subset (Finset.subset_univ F) (fun c _ hc => hout c hc)]
  rw [← Finset.sum_coe_sort F f]
  exact (Equiv.sum_comp eF (fun y : {c : Fin q // c ∈ F} => f y.1)).symm

/-- Helper: partial sum over `F` is at most total sum over `Fin q` for nonnegative terms. -/
private lemma sum_equiv_le_sum_univ {q : ℕ} (F : Finset (Fin q)) (f : Fin q → ℝ)
    (hf : ∀ c, 0 ≤ f c) :
    let eF : Fin F.card ≃ {c : Fin q // c ∈ F} := F.equivFin.symm
    ∑ b : Fin F.card, f (eF b).1 ≤ ∑ c : Fin q, f c := by
  intro eF
  have h1 : ∑ b : Fin F.card, f (eF b).1 = ∑ c ∈ F, f c := by
    rw [← Finset.sum_coe_sort F f]
    exact Equiv.sum_comp eF (fun y : {c : Fin q // c ∈ F} => f y.1)
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Exact non-root marginal invariant for ALL extendible pinnings on ALL finite trees
with branching `≤ Δ - 1` and `q ≥ Δ + 1`:
every unpinned vertex satisfies `p(c) ≤ 1/2` and `∑_c (-log(1 - p(c))) ≤ 2 log 2`! -/
private lemma nonroot_treeMarg_bounds {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q) :
    ∀ {T : FinTree}, T.nonRootBranchBound (Δ - 1) →
      ∀ (τ : Pinning q T), 0 < treeZ τ → rootPin τ = none →
        (∀ c : Fin q, treeMarg τ c ≤ 1 / 2) ∧
        (∑ c : Fin q, -Real.log (1 - treeMarg τ c) ≤ 2 * Real.log 2) := by
  intro T
  induction T with
  | node d ch ih =>
    intro ⟨hd_le, hch_bd⟩ τ hZ hroot
    cases τ with
    | pin _ _ c₀ sub =>
      cases c₀ with
      | some a => simp [rootPin] at hroot
      | none =>
        have hZi : ∀ i : Fin d, 0 < treeZ (sub i) := fun i => treeZ_child_pos hZ i
        have hmarg_eq : ∀ c, treeMarg (.pin d ch none sub) c =
            treeRec (fun i => treeMarg (sub i)) c :=
          fun c => treeMarg_unpinned_eq_treeRec hZ c
        let pin : Fin d → Option (Fin q) := fun i => rootPin (sub i)
        let U := Finset.univ.filter fun i : Fin d => pin i = none
        let F := Finset.univ.filter fun c : Fin q => ∀ i : Fin d, pin i ≠ some c
        have hcard_ge := card_availColors_ge pin
        change q + U.card ≤ F.card + d at hcard_ge
        have hF_ge : U.card + 2 ≤ F.card := by omega
        have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
        have hih_u : ∀ i, pin i = none →
            (∀ c : Fin q, treeMarg (sub i) c ≤ 1 / 2) ∧
            (∑ c : Fin q, -Real.log (1 - treeMarg (sub i) c) ≤ 2 * Real.log 2) :=
          fun i hi => ih i (hch_bd i) (sub i) (hZi i) hi
        have hp_pin : ∀ i a, pin i = some a → ∀ c : Fin q, treeMarg (sub i) c = if c = a then 1 else 0 :=
          fun i a hi c => treeMarg_eq_of_rootPin_some (hZi i) hi c
        have hp_lt1 : ∀ i, pin i = none → ∀ c : Fin q, (∀ j, pin j ≠ some c) → treeMarg (sub i) c < 1 := by
          intro i hi c _; linarith [(hih_u i hi).1 c]
        obtain ⟨_, _, hrec_out, hrec_in, _⟩ := treeRec_restrict pin (fun i => treeMarg (sub i)) hp_pin hp_lt1 hF_ne
        let eU : Fin U.card ≃ {i : Fin d // i ∈ U} := U.equivFin.symm
        let eF : Fin F.card ≃ {c : Fin q // c ∈ F} := F.equivFin.symm
        let p' : Fin U.card → Fin F.card → ℝ := fun j b => treeMarg (sub (eU j).1) (eF b).1
        have hsum_ent_eq : ∑ c : Fin q, -Real.log (1 - treeMarg (.pin d ch none sub) c) =
            ∑ b : Fin F.card, -Real.log (1 - treeRec p' b) := by
          have h1 := sum_fin_eq_sum_filter_equiv F (fun c => -Real.log (1 - treeMarg (.pin d ch none sub) c))
            (fun c hc => by rw [hmarg_eq c, hrec_out c hc]; simp)
          rw [h1]
          exact Finset.sum_congr rfl fun b _ => by rw [hmarg_eq (eF b).1, hrec_in b]
        by_cases hU0 : U.card = 0
        · have hrec_unif : ∀ b : Fin F.card, treeRec p' b = 1 / (F.card : ℝ) := by
            intro b
            unfold treeRec
            have : IsEmpty (Fin U.card) := by rw [hU0]; infer_instance
            simp [Finset.prod_empty]
          have hF2 : 2 ≤ F.card := by omega
          have hF2R : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF2
          refine ⟨?_, ?_⟩
          · intro c
            by_cases hc : c ∈ F
            · let b : Fin F.card := eF.symm ⟨c, hc⟩
              have hb : (eF b).1 = c := congrArg Subtype.val (eF.apply_symm_apply ⟨c, hc⟩)
              rw [← hb, hmarg_eq, hrec_in b, hrec_unif b]
              exact one_div_le_one_div_of_le (by norm_num) hF2R
            · rw [hmarg_eq c, hrec_out c hc]; norm_num
          · rw [hsum_ent_eq]
            simp_rw [hrec_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact uniform_ent_bound hF2
        · have hd'_ge1 : 1 ≤ U.card := by omega
          let ζ0 : Fin U.card → ℝ := fun _ => 2 * Real.log 2 - 1
          have hζ_lo : ∀ j, 0 ≤ ζ0 j := fun _ => by dsimp only [ζ0]; linarith [log_two_ge]
          have hζ_hi : ∀ j, ζ0 j ≤ 2 * Real.log 2 - 1 := fun _ => le_rfl
          have hp'_lo : ∀ j b, 0 ≤ p' j b := fun j b => treeMarg_nonneg (hZi (eU j).1) (eF b).1
          have hp'_hi : ∀ j b, p' j b < 1 := fun j b => by
            have hj_pin : pin (eU j).1 = none := (Finset.mem_filter.mp (eU j).2).2
            linarith [(hih_u (eU j).1 hj_pin).1 (eF b).1]
          have hp'_ent : ∀ j, ∑ b : Fin F.card, -Real.log (1 - p' j b) ≤ 1 + ζ0 j := by
            intro j
            have hj_pin : pin (eU j).1 = none := (Finset.mem_filter.mp (eU j).2).2
            have hle := sum_equiv_le_sum_univ F
              (fun c => -Real.log (1 - treeMarg (sub (eU j).1) c))
              (fun c => by
                have h1 : 0 < 1 - treeMarg (sub (eU j).1) c := by linarith [(hih_u (eU j).1 hj_pin).1 c]
                have h2 : 1 - treeMarg (sub (eU j).1) c ≤ 1 := by linarith [treeMarg_nonneg (hZi (eU j).1) c]
                linarith [Real.log_nonpos h1.le h2])
            have h2 := (hih_u (eU j).1 hj_pin).2
            dsimp only [p', ζ0]; linarith
          obtain ⟨_, _, hg_mv, hmv_le, hg_ent, _⟩ :=
            sharpened_marginal_and_diag_bound hd'_ge1 hF_ge ζ0 hζ_lo hζ_hi p' hp'_lo hp'_hi hp'_ent
          have hcv_le1 : Real.exp (((U.card : ℝ) + ∑ j : Fin U.card, ζ0 j) / ((F.card : ℝ) - 1)) /
              ((F.card : ℝ) - 1) ≤ 1 := cv_le_one hd'_ge1 hF_ge ζ0 hζ_hi
          have hcv_pos : 0 < Real.exp (((U.card : ℝ) + ∑ j : Fin U.card, ζ0 j) / ((F.card : ℝ) - 1)) /
              ((F.card : ℝ) - 1) := by
            have hF3 : (3 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (by omega : 3 ≤ F.card)
            exact div_pos (Real.exp_pos _) (by linarith)
          have hz_le : zDef (Real.exp (((U.card : ℝ) + ∑ j : Fin U.card, ζ0 j) / ((F.card : ℝ) - 1)) /
              ((F.card : ℝ) - 1)) ≤ 2 * Real.log 2 - 1 := by
            rw [← zDef_one]; exact zDef_mono hcv_pos (by norm_num) hcv_le1
          refine ⟨?_, ?_⟩
          · intro c
            by_cases hc : c ∈ F
            · let b : Fin F.card := eF.symm ⟨c, hc⟩
              have hb : (eF b).1 = c := congrArg Subtype.val (eF.apply_symm_apply ⟨c, hc⟩)
              rw [← hb, hmarg_eq, hrec_in b]
              exact le_trans (hg_mv b) hmv_le
            · rw [hmarg_eq c, hrec_out c hc]; norm_num
          · rw [hsum_ent_eq]; linarith

/-- Elementary continuity of finite products on a set. -/
private lemma continuousOn_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (S : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t => ∏ i ∈ s, f i t) S := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary continuity of finite sums on a set. -/
private lemma continuousOn_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (S : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) S := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary derivative of finite sums. -/
private lemma hasDerivAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasDerivAt_const t 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Product-rule formula for `∏_{i ∈ U} (1 - p_i(x))` under Riemannian velocity law
`p'_i(t) = √(p_i(t)) (1 - p_i(t)) v_i` — NO division by `1 - p_i` or `√(p_i)` anywhere! -/
private lemma hasDerivAt_prod_one_sub_riem {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (p : ι → ℝ → ℝ) (v : ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ U, HasDerivAt (p i) (Real.sqrt (p i t) * (1 - p i t) * v i) t) :
    HasDerivAt (fun x => ∏ i ∈ U, (1 - p i x))
      ((∏ i ∈ U, (1 - p i t)) * (-∑ i ∈ U, Real.sqrt (p i t) * v i)) t := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, neg_zero, mul_zero]
    exact hasDerivAt_const t 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_d : HasDerivAt (fun x => 1 - p a x) (-(Real.sqrt (p a t) * (1 - p a t) * v a)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hp a (Finset.mem_insert_self a s))
      exact h.congr_deriv (by ring)
    have hs_d := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    exact (ha_d.mul hs_d).congr_deriv (by ring)

/-- Simultaneous rational-interpolated marginal curve `p(t)` (`t ∈ [0, 1]`) for two pinnings
`τ₁, τ₂` on a finite rooted tree `T`.
At depth budget `L = 0`, it interpolates between `treeMarg τ₁` and `treeMarg τ₂` via
`θ(t) = t² / ((1 - t)² + t²)`. At depth budget `L + 1`, it propagates through `treeRec`. -/
noncomputable def interpMarg {q : ℕ} :
    ℕ → ∀ {T : FinTree}, Pinning q T → Pinning q T → ℝ → Fin q → ℝ
  | 0, _, τ₁, τ₂, t, c =>
      match rootPin τ₁ with
      | some c₀ => if c = c₀ then 1 else 0
      | none =>
          let w0 := (1 - t) ^ 2
          let w1 := t ^ 2
          (w0 * treeMarg τ₁ c + w1 * treeMarg τ₂ c) / (w0 + w1)
  | _ + 1, .node _ _, .pin _ _ (some c₀) _, .pin _ _ _ _, _, c =>
      if c = c₀ then 1 else 0
  | L + 1, .node _ _, .pin _ _ none sub₁, .pin _ _ _ sub₂, t, c =>
      treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t) c

/-- Rational base-layer interpolation bounds: for any two distributions `p₁, p₂` in `[0, 1/2]^q`
with `∑ -log(1 - p_j(c)) ≤ 2 log 2`, the curve `((1 - t)² p₁ + t² p₂) / ((1 - t)² + t²)` stays
in the same convex domain and has Riemannian velocity squared `∑ v_c² ≤ 128` for EVERY `t ∈ (0, 1)`. -/
private lemma rational_interp_bounds {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (h1_lo : ∀ c, 0 ≤ p₁ c) (h1_hi : ∀ c, p₁ c ≤ 1 / 2) (h1_sum : ∑ c, p₁ c = 1)
    (h1_ent : ∑ c, -Real.log (1 - p₁ c) ≤ 2 * Real.log 2)
    (h2_lo : ∀ c, 0 ≤ p₂ c) (h2_hi : ∀ c, p₂ c ≤ 1 / 2) (h2_sum : ∑ c, p₂ c = 1)
    (h2_ent : ∑ c, -Real.log (1 - p₂ c) ≤ 2 * Real.log 2) :
    let cur : ℝ → Fin q → ℝ := fun t c =>
      ((1 - t) ^ 2 * p₁ c + t ^ 2 * p₂ c) / ((1 - t) ^ 2 + t ^ 2)
    (∀ c, cur 0 c = p₁ c) ∧
    (∀ c, cur 1 c = p₂ c) ∧
    (∀ c, ContinuousOn (fun t => cur t c) (Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ c, 0 ≤ cur t c ∧ cur t c ≤ 1 / 2) ∧
      (∑ c, cur t c = 1) ∧
      (∑ c, -Real.log (1 - cur t c) ≤ 1 + (2 * Real.log 2 - 1))) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ v : Fin q → ℝ,
        (∀ c, HasDerivAt (fun s => cur s c) (Real.sqrt (cur t c) * (1 - cur t c) * v c) t) ∧
        ∑ c : Fin q, v c ^ 2 ≤ 128) := by
  intro cur
  have hden_ge : ∀ t : ℝ, (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := fun t => by
    nlinarith [sq_nonneg (2 * t - 1)]
  have hden_pos : ∀ t : ℝ, 0 < (1 - t) ^ 2 + t ^ 2 := fun t => by linarith [hden_ge t]
  refine ⟨fun c => by dsimp only [cur]; norm_num, fun c => by dsimp only [cur]; norm_num, ?_, ?_, ?_⟩
  · intro c
    have hnum : ContinuousOn (fun t : ℝ => (1 - t) ^ 2 * p₁ c + t ^ 2 * p₂ c) (Set.Icc 0 1) := by
      fun_prop
    have hden : ContinuousOn (fun t : ℝ => (1 - t) ^ 2 + t ^ 2) (Set.Icc 0 1) := by
      fun_prop
    exact hnum.div hden fun t _ => (hden_pos t).ne'
  · intro t _
    set D := (1 - t) ^ 2 + t ^ 2
    have hD_pos : 0 < D := hden_pos t
    set lam := t ^ 2 / D
    have hl0 : 0 ≤ lam := by positivity
    have hl1 : lam ≤ 1 := by
      dsimp only [lam, D]; rw [div_le_one hD_pos]; nlinarith [sq_nonneg (1 - t)]
    have h1ml : 1 - lam = (1 - t) ^ 2 / D := by
      have hne : (1 - t) ^ 2 + t ^ 2 ≠ 0 := hD_pos.ne'
      dsimp only [lam, D]; field_simp [hne]; ring
    have hcur_eq : ∀ c, cur t c = (1 - lam) * p₁ c + lam * p₂ c := fun c => by
      dsimp only [cur]; rw [h1ml]; dsimp only [lam, D]; field_simp [hD_pos.ne']
    refine ⟨fun c => ⟨by rw [hcur_eq c]; nlinarith [h1_lo c, h2_lo c],
        by rw [hcur_eq c]; nlinarith [h1_hi c, h2_hi c]⟩, ?_, ?_⟩
    · simp_rw [hcur_eq, Finset.sum_add_distrib, ← Finset.mul_sum, h1_sum, h2_sum]; ring
    · have hpt : ∀ c, -Real.log (1 - cur t c) ≤
          (1 - lam) * (-Real.log (1 - p₁ c)) + lam * (-Real.log (1 - p₂ c)) := fun c => by
        rw [hcur_eq c]
        exact neg_log_one_sub_convex (by linarith [h1_hi c]) (by linarith [h2_hi c]) hl0 hl1
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hpt c
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      nlinarith
  · intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    set A := (1 - t) ^ 2
    set B := t ^ 2
    set D := A + B
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hD_ge : (1 / 2 : ℝ) ≤ D := hden_ge t
    have hD_pos : 0 < D := by linarith
    have hderiv_cur : ∀ c : Fin q,
        HasDerivAt (fun s => cur s c) (2 * t * (1 - t) * (p₂ c - p₁ c) / D ^ 2) t := by
      intro c
      have h1ms : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have h := (hasDerivAt_one_sub t).pow 2
        exact h.congr_deriv (by ring)
      have hs2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h := hasDerivAt_pow 2 t
        exact h.congr_deriv (by ring)
      have hnum : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 * p₁ c + s ^ 2 * p₂ c)
          ((-2 * (1 - t)) * p₁ c + (2 * t) * p₂ c) t :=
        (h1ms.mul_const (p₁ c)).add (hs2.mul_const (p₂ c))
      have hden : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 + s ^ 2) (-2 * (1 - t) + 2 * t) t :=
        h1ms.add hs2
      exact (hnum.div hden hD_pos.ne').congr_deriv (by dsimp only [D, A, B]; field_simp [hD_pos.ne']; ring)
    let v : Fin q → ℝ := fun c =>
      if p₁ c = 0 ∧ p₂ c = 0 then 0
      else (2 * t * (1 - t) * (p₂ c - p₁ c) / D ^ 2) / (Real.sqrt (cur t c) * (1 - cur t c))
    refine ⟨v, ?_, ?_⟩
    · intro c
      dsimp only [v]
      split_ifs with h0
      · obtain ⟨hp1, hp2⟩ := h0
        have hder := hderiv_cur c
        rw [hp1, hp2] at hder
        exact hder.congr_deriv (by ring)
      · have hpos_num : 0 < A * p₁ c + B * p₂ c := by
          have h1nn := h1_lo c
          have h2nn := h2_lo c
          by_contra hle
          have hzero : A * p₁ c + B * p₂ c = 0 := le_antisymm (le_of_not_gt hle) (by positivity)
          have hp1_0 : p₁ c = 0 := by nlinarith
          have hp2_0 : p₂ c = 0 := by nlinarith
          exact h0 ⟨hp1_0, hp2_0⟩
        have hcur_pos : 0 < cur t c := div_pos hpos_num hD_pos
        have hcur_le : cur t c ≤ 1 / 2 := by
          dsimp only [cur]; rw [div_le_iff₀ hD_pos]; nlinarith [h1_hi c, h2_hi c]
        have h1mcur_pos : 0 < 1 - cur t c := by linarith
        have hfac_ne : Real.sqrt (cur t c) * (1 - cur t c) ≠ 0 :=
          (mul_pos (Real.sqrt_pos.mpr hcur_pos) h1mcur_pos).ne'
        exact (hderiv_cur c).congr_deriv (by field_simp [hfac_ne])
    · have hv_pt : ∀ c : Fin q, v c ^ 2 ≤ 64 * (p₁ c + p₂ c) := by
        intro c
        dsimp only [v]
        split_ifs with h0
        · rw [h0.1, h0.2]; norm_num
        · have hpos_num : 0 < A * p₁ c + B * p₂ c := by
            have h1nn := h1_lo c
            have h2nn := h2_lo c
            by_contra hle
            have hzero : A * p₁ c + B * p₂ c = 0 := le_antisymm (le_of_not_gt hle) (by positivity)
            exact h0 ⟨by nlinarith, by nlinarith⟩
          have hcur_pos : 0 < cur t c := div_pos hpos_num hD_pos
          have hcur_le : cur t c ≤ 1 / 2 := by
            dsimp only [cur]; rw [div_le_iff₀ hD_pos]; nlinarith [h1_hi c, h2_hi c]
          have h1mcur_ge : (1 / 2 : ℝ) ≤ 1 - cur t c := by linarith
          have h1mcur_pos : 0 < 1 - cur t c := by linarith
          set α := Real.sqrt (p₁ c)
          set β := Real.sqrt (p₂ c)
          have hα2 : α ^ 2 = p₁ c := Real.sq_sqrt (h1_lo c)
          have hβ2 : β ^ 2 = p₂ c := Real.sq_sqrt (h2_lo c)
          have hdiff_fac : p₂ c - p₁ c = (β - α) * (α + β) := by
            rw [← hα2, ← hβ2]; ring
          have hsos : A * B * (α + β) ^ 2 ≤ D * (A * p₁ c + B * p₂ c) := by
            rw [← hα2, ← hβ2]
            dsimp only [D]
            nlinarith [sq_nonneg (A * α - B * β)]
          have hsq_rew : ((2 * t * (1 - t) * (p₂ c - p₁ c) / D ^ 2) /
              (Real.sqrt (cur t c) * (1 - cur t c))) ^ 2 =
              (4 * (β - α) ^ 2 * (A * B * (α + β) ^ 2)) /
                (D ^ 3 * (A * p₁ c + B * p₂ c) * (1 - cur t c) ^ 2) := by
            rw [div_pow, div_pow, mul_pow (Real.sqrt (cur t c)), Real.sq_sqrt hcur_pos.le, hdiff_fac]
            have hcur_def : cur t c = (A * p₁ c + B * p₂ c) / D := rfl
            rw [hcur_def]
            have hAB : (2 * t * (1 - t)) ^ 2 = 4 * A * B := by dsimp only [A, B]; ring
            have hnum_rw : (2 * t * (1 - t) * ((β - α) * (α + β))) ^ 2 =
                4 * (β - α) ^ 2 * (A * B * (α + β) ^ 2) := by
              rw [mul_pow, hAB]; ring
            rw [hnum_rw]
            field_simp [hD_pos.ne', hpos_num.ne', h1mcur_pos.ne']
          rw [hsq_rew]
          have hden_big : 0 < D ^ 3 * (A * p₁ c + B * p₂ c) * (1 - cur t c) ^ 2 := by positivity
          have hstep1 : (4 * (β - α) ^ 2 * (A * B * (α + β) ^ 2)) /
              (D ^ 3 * (A * p₁ c + B * p₂ c) * (1 - cur t c) ^ 2) ≤
              (4 * (β - α) ^ 2 * (D * (A * p₁ c + B * p₂ c))) /
              (D ^ 3 * (A * p₁ c + B * p₂ c) * (1 - cur t c) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsos (by positivity)) hden_big.le
          have hstep2 : (4 * (β - α) ^ 2 * (D * (A * p₁ c + B * p₂ c))) /
              (D ^ 3 * (A * p₁ c + B * p₂ c) * (1 - cur t c) ^ 2) =
              4 * (β - α) ^ 2 / (D ^ 2 * (1 - cur t c) ^ 2) := by
            field_simp [hD_pos.ne', hpos_num.ne', h1mcur_pos.ne']
          have hdenom_lb : (1 / 16 : ℝ) ≤ D ^ 2 * (1 - cur t c) ^ 2 := by
            have h1 : (1 / 4 : ℝ) ≤ D ^ 2 := by nlinarith only [hD_ge]
            have h2 : (1 / 4 : ℝ) ≤ (1 - cur t c) ^ 2 := by nlinarith only [h1mcur_ge]
            nlinarith only [h1, h2]
          have hstep3 : 4 * (β - α) ^ 2 / (D ^ 2 * (1 - cur t c) ^ 2) ≤ 64 * (β - α) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have h1 := mul_le_mul_of_nonneg_right hdenom_lb (show 0 ≤ 64 * (β - α) ^ 2 by positivity)
            linarith only [h1]
          have hba_le : (β - α) ^ 2 ≤ p₁ c + p₂ c := by
            have hα0 : 0 ≤ α := Real.sqrt_nonneg _
            have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
            have hmul0 : 0 ≤ α * β := mul_nonneg hα0 hβ0
            nlinarith only [hα2, hβ2, hmul0]
          linarith only [hstep1, hstep2, hstep3, hba_le]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hv_pt c
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h1_sum, h2_sum] at hsum
      linarith

/-- Inductive curve contraction on non-root subtrees (`L` contraction steps):
for every finite non-root tree `T` with branching `≤ Δ - 1` (`Δ ≥ 2`, `q ≥ Δ + 1`) and any two
extendible pinnings `τ₁, τ₂` satisfying `AgreeBelow (L + 1) τ₁ τ₂`, the simultaneous curve
`interpMarg L τ₁ τ₂ t` stays inside the invariant convex domain and contracts its weighted
Riemannian velocity squared by `(1 - 1 / (10 * q)) ^ L`. -/
private lemma nonroot_interp_bounds {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q) :
    ∀ (L : ℕ) {T : FinTree}, T.nonRootBranchBound (Δ - 1) →
      ∀ (τ₁ τ₂ : Pinning q T),
        0 < treeZ τ₁ → 0 < treeZ τ₂ → AgreeBelow (L + 1) τ₁ τ₂ →
        (∀ c₀, rootPin τ₁ = some c₀ → ∀ t c, interpMarg L τ₁ τ₂ t c = if c = c₀ then 1 else 0) ∧
        (rootPin τ₁ = none →
          ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ ≤ 2 * Real.log 2 - 1 ∧
            (∀ c, interpMarg L τ₁ τ₂ 0 c = treeMarg τ₁ c) ∧
            (∀ c, interpMarg L τ₁ τ₂ 1 c = treeMarg τ₂ c) ∧
            (∀ c, ContinuousOn (fun t => interpMarg L τ₁ τ₂ t c) (Set.Icc 0 1)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              (∀ c, 0 ≤ interpMarg L τ₁ τ₂ t c ∧ interpMarg L τ₁ τ₂ t c ≤ 1 / 2) ∧
              (∑ c, interpMarg L τ₁ τ₂ t c = 1) ∧
              (∑ c, -Real.log (1 - interpMarg L τ₁ τ₂ t c) ≤ 1 + ζ)) ∧
            (∀ t ∈ Set.Ioo (0 : ℝ) 1,
              ∃ v : Fin q → ℝ,
                (∀ c, HasDerivAt (fun s => interpMarg L τ₁ τ₂ s c)
                  (Real.sqrt (interpMarg L τ₁ τ₂ t c) * (1 - interpMarg L τ₁ τ₂ t c) * v c) t) ∧
                (1 / (1 - ζ)) * (∑ c : Fin q, v c ^ 2) ≤
                  (128 / (2 - 2 * Real.log 2)) * (1 - 1 / (10 * (q : ℝ))) ^ L)) := by
  intro L
  induction L with
  | zero =>
    intro T hT τ₁ τ₂ hZ₁ hZ₂ hagree
    have hroot_eq : rootPin τ₁ = rootPin τ₂ := by
      cases τ₁; cases τ₂; exact hagree.1
    refine ⟨?_, ?_⟩
    · intro c₀ hr t c
      unfold interpMarg; rw [hr]
    · intro hr1
      have hr2 : rootPin τ₂ = none := hroot_eq.symm.trans hr1
      obtain ⟨h1_hi, h1_ent⟩ := nonroot_treeMarg_bounds hΔ hq hT τ₁ hZ₁ hr1
      obtain ⟨h2_hi, h2_ent⟩ := nonroot_treeMarg_bounds hΔ hq hT τ₂ hZ₂ hr2
      obtain ⟨h0, h1, hcont, hdom, hvel⟩ := rational_interp_bounds
        (treeMarg τ₁) (treeMarg τ₂)
        (treeMarg_nonneg hZ₁) h1_hi (treeMarg_sum_one hZ₁) h1_ent
        (treeMarg_nonneg hZ₂) h2_hi (treeMarg_sum_one hZ₂) h2_ent
      have hfun_eq : ∀ t c, interpMarg 0 τ₁ τ₂ t c =
          ((1 - t) ^ 2 * treeMarg τ₁ c + t ^ 2 * treeMarg τ₂ c) / ((1 - t) ^ 2 + t ^ 2) := by
        intro t c; unfold interpMarg; rw [hr1]
      refine ⟨2 * Real.log 2 - 1, by linarith [log_two_ge], le_rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; rw [hfun_eq]; exact h0 c
      · intro c; rw [hfun_eq]; exact h1 c
      · intro c; simpa only [hfun_eq] using hcont c
      · intro t ht; simpa only [hfun_eq] using hdom t ht
      · intro t ht
        obtain ⟨v, hdv, hv128⟩ := hvel t ht
        refine ⟨v, fun c => by simpa only [hfun_eq] using hdv c, ?_⟩
        have hdenom_eq : 1 - (2 * Real.log 2 - 1) = 2 - 2 * Real.log 2 := by ring
        have hdenom_pos : 0 < 2 - 2 * Real.log 2 := by linarith [zmax_le_99_div_256]
        rw [hdenom_eq, pow_zero, mul_one]
        have hrew : 1 / (2 - 2 * Real.log 2) * ∑ c : Fin q, v c ^ 2 =
            (∑ c : Fin q, v c ^ 2) / (2 - 2 * Real.log 2) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hv128 hdenom_pos.le
  | succ L ih =>
    intro T hT τ₁ τ₂ hZ₁ hZ₂ hagree
    cases T with
    | node d ch =>
      cases τ₁ with
      | pin _ _ c₁ sub₁ =>
        cases τ₂ with
        | pin _ _ c₂ sub₂ =>
          obtain ⟨hc_eq, hsub_ag⟩ := hagree
          subst hc_eq
          refine ⟨?_, ?_⟩
          · intro c₀ hr t c
            have hc1 : c₁ = some c₀ := hr
            subst hc1
            rfl
          · intro hr1
            have hc1 : c₁ = none := hr1
            subst hc1
            obtain ⟨hd_le, hch_bd⟩ := hT
            have hZi₁ : ∀ i : Fin d, 0 < treeZ (sub₁ i) := fun i => treeZ_child_pos hZ₁ i
            have hZi₂ : ∀ i : Fin d, 0 < treeZ (sub₂ i) := fun i => treeZ_child_pos hZ₂ i
            have hsub_pin_eq : ∀ i : Fin d, rootPin (sub₁ i) = rootPin (sub₂ i) :=
              fun i => rootPin_eq_of_agreeBelow_succ (hsub_ag i)
            let pin : Fin d → Option (Fin q) := fun i => rootPin (sub₁ i)
            let U := Finset.univ.filter fun i : Fin d => pin i = none
            let F := Finset.univ.filter fun c : Fin q => ∀ i : Fin d, pin i ≠ some c
            have hcard_ge := card_availColors_ge pin
            change q + U.card ≤ F.card + d at hcard_ge
            have hF_ge : U.card + 2 ≤ F.card := by omega
            have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
            let eU : Fin U.card ≃ {i : Fin d // i ∈ U} := U.equivFin.symm
            let eF : Fin F.card ≃ {c : Fin q // c ∈ F} := F.equivFin.symm
            -- Extract IH for every child i
            have hih_all : ∀ i : Fin d,
                (∀ c₀, pin i = some c₀ → ∀ t c, interpMarg L (sub₁ i) (sub₂ i) t c = if c = c₀ then 1 else 0) ∧
                (pin i = none → _) :=
              fun i => ih (hch_bd i) (sub₁ i) (sub₂ i) (hZi₁ i) (hZi₂ i) (hsub_ag i)
            have h_child_pin : ∀ i a, pin i = some a → ∀ t c,
                interpMarg L (sub₁ i) (sub₂ i) t c = if c = a then 1 else 0 :=
              fun i a hi => (hih_all i).1 a hi
            -- Choose time-independent ζ_j for each unpinned child j : Fin U.card
            have hex_u : ∀ j : Fin U.card,
                ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ ≤ 2 * Real.log 2 - 1 ∧
                  (∀ c, interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) 0 c = treeMarg (sub₁ (eU j).1) c) ∧
                  (∀ c, interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) 1 c = treeMarg (sub₂ (eU j).1) c) ∧
                  (∀ c, ContinuousOn (fun t => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c) (Set.Icc 0 1)) ∧
                  (∀ t ∈ Set.Icc (0 : ℝ) 1,
                    (∀ c, 0 ≤ interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c ∧
                          interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c ≤ 1 / 2) ∧
                    (∑ c, interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c = 1) ∧
                    (∑ c, -Real.log (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c) ≤ 1 + ζ)) ∧
                  (∀ t ∈ Set.Ioo (0 : ℝ) 1,
                    ∃ v : Fin q → ℝ,
                      (∀ c, HasDerivAt (fun s => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s c)
                        (Real.sqrt (interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c) *
                          (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c) * v c) t) ∧
                      (1 / (1 - ζ)) * (∑ c : Fin q, v c ^ 2) ≤
                        (128 / (2 - 2 * Real.log 2)) * (1 - 1 / (10 * (q : ℝ))) ^ L) :=
              fun j => (hih_all (eU j).1).2 (Finset.mem_filter.mp (eU j).2).2
            choose ζ hζ_lo hζ_hi _hu0 _hu1 _hu_cont hu_dom hu_vel using hex_u
            -- Endpoints of ALL children (pinned and unpinned)
            have hall0 : ∀ i c, interpMarg L (sub₁ i) (sub₂ i) 0 c = treeMarg (sub₁ i) c := by
              intro i c
              by_cases hi : i ∈ U
              · obtain ⟨_, _, _, h0i, _, _, _, _⟩ := (hih_all i).2 (Finset.mem_filter.mp hi).2
                exact h0i c
              · have hne : pin i ≠ none := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                cases hpi : pin i with
                | none => exact absurd hpi hne
                | some a =>
                  rw [h_child_pin i a hpi 0 c]
                  exact (treeMarg_eq_of_rootPin_some (hZi₁ i) hpi c).symm
            have hall1 : ∀ i c, interpMarg L (sub₁ i) (sub₂ i) 1 c = treeMarg (sub₂ i) c := by
              intro i c
              by_cases hi : i ∈ U
              · obtain ⟨_, _, _, _, h1i, _, _, _⟩ := (hih_all i).2 (Finset.mem_filter.mp hi).2
                exact h1i c
              · have hne : pin i ≠ none := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                cases hpi : pin i with
                | none => exact absurd hpi hne
                | some a =>
                  rw [h_child_pin i a hpi 1 c]
                  have hpi2 : rootPin (sub₂ i) = some a := (hsub_pin_eq i).symm.trans hpi
                  exact (treeMarg_eq_of_rootPin_some (hZi₂ i) hpi2 c).symm
            have h0_eq : ∀ c, interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) 0 c =
                treeMarg (.pin d ch none sub₁) c := by
              intro c
              rw [treeMarg_unpinned_eq_treeRec hZ₁ c]
              change treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) 0) c = _
              have hfun : (fun i => interpMarg L (sub₁ i) (sub₂ i) 0) = (fun i => treeMarg (sub₁ i)) := by
                funext i c'; exact hall0 i c'
              rw [hfun]
            have h1_eq : ∀ c, interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) 1 c =
                treeMarg (.pin d ch none sub₂) c := by
              intro c
              rw [treeMarg_unpinned_eq_treeRec hZ₂ c]
              change treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) 1) c = _
              have hfun : (fun i => interpMarg L (sub₁ i) (sub₂ i) 1) = (fun i => treeMarg (sub₂ i)) := by
                funext i c'; exact hall1 i c'
              rw [hfun]
            -- Restriction at every t ∈ [0, 1]
            have hrest : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                let p := fun i => interpMarg L (sub₁ i) (sub₂ i) t
                let p' : Fin U.card → Fin F.card → ℝ := fun j b => p (eU j).1 (eF b).1
                (∀ c, c ∉ F → ∏ i : Fin d, (1 - p i c) = 0) ∧
                (∀ c ∈ F, ∏ i : Fin d, (1 - p i c) = ∏ i ∈ U, (1 - p i c)) ∧
                (∀ c, c ∉ F → treeRec p c = 0) ∧
                (∀ b : Fin F.card, treeRec p (eF b).1 = treeRec p' b) ∧
                (0 < ∑ c : Fin q, ∏ i : Fin d, (1 - p i c)) := by
              intro t ht
              refine treeRec_restrict pin (fun i => interpMarg L (sub₁ i) (sub₂ i) t)
                (fun i a hi c => h_child_pin i a hi t c) ?_ hF_ne
              intro i hi c _
              have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              let j := eU.symm ⟨i, hiU⟩
              have hj : (eU j).1 = i := congrArg Subtype.val (eU.apply_symm_apply ⟨i, hiU⟩)
              have hle := ((hu_dom j t ht).1 c).2
              rw [hj] at hle; linarith
            -- Continuity on [0, 1] for all c
            have hcont_all : ∀ c, ContinuousOn
                (fun t => interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) t c)
                (Set.Icc 0 1) := by
              intro c
              have hchild_cont : ∀ i : Fin d, ∀ a : Fin q,
                  ContinuousOn (fun t => 1 - interpMarg L (sub₁ i) (sub₂ i) t a) (Set.Icc 0 1) := by
                intro i a
                by_cases hi : i ∈ U
                · obtain ⟨_, _, _, _, _, hconti, _, _⟩ := (hih_all i).2 (Finset.mem_filter.mp hi).2
                  exact continuousOn_const.sub (hconti a)
                · have hne : pin i ≠ none := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                  cases hpi : pin i with
                  | none => exact absurd hpi hne
                  | some c0 =>
                    have hcst : (fun t => 1 - interpMarg L (sub₁ i) (sub₂ i) t a) =
                        fun _ => 1 - (if a = c0 then (1 : ℝ) else 0) := by
                      funext t; rw [h_child_pin i c0 hpi t a]
                    rw [hcst]; exact continuousOn_const
              have hnum_cont : ContinuousOn
                  (fun t => ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) t c)) (Set.Icc 0 1) :=
                continuousOn_finset_prod' Finset.univ _ _ fun i _ => hchild_cont i c
              have hden_cont : ContinuousOn
                  (fun t => ∑ a : Fin q, ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) t a))
                  (Set.Icc 0 1) :=
                continuousOn_finset_sum' Finset.univ _ _ fun a _ =>
                  continuousOn_finset_prod' Finset.univ _ _ fun i _ => hchild_cont i a
              exact hnum_cont.div hden_cont fun t ht => (hrest t ht).2.2.2.2.ne'
            -- Split on whether U.card = 0 (all children pinned) or U.card ≥ 1!
            by_cases hU0 : U.card = 0
            · refine ⟨2 * Real.log 2 - 1, by linarith [log_two_ge], le_rfl, h0_eq, h1_eq, hcont_all, ?_, ?_⟩
              · intro t ht
                obtain ⟨_, _, hrec_out, hrec_in, _⟩ := hrest t ht
                have hrec_unif : ∀ b : Fin F.card,
                    treeRec (fun j : Fin U.card => fun b' : Fin F.card =>
                      interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t (eF b').1) b = 1 / (F.card : ℝ) := by
                  intro b; unfold treeRec
                  have : IsEmpty (Fin U.card) := by rw [hU0]; infer_instance
                  simp [Finset.prod_empty]
                have hF2 : 2 ≤ F.card := by omega
                have hF2R : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF2
                refine ⟨fun c => ?_, ?_, ?_⟩
                · by_cases hc : c ∈ F
                  · let b := eF.symm ⟨c, hc⟩
                    have hb : (eF b).1 = c := congrArg Subtype.val (eF.apply_symm_apply ⟨c, hc⟩)
                    change 0 ≤ treeRec _ c ∧ treeRec _ c ≤ 1 / 2
                    rw [← hb, hrec_in b, hrec_unif b]
                    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hF2R⟩
                  · change 0 ≤ treeRec _ c ∧ treeRec _ c ≤ 1 / 2
                    rw [hrec_out c hc]; norm_num
                · change ∑ c : Fin q, treeRec _ c = 1
                  rw [sum_fin_eq_sum_filter_equiv F _ hrec_out]
                  have hsum_eq : ∑ b : Fin F.card, treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t) (eF b).1 =
                      ∑ b : Fin F.card, (1 / (F.card : ℝ)) :=
                    Finset.sum_congr rfl fun b _ => by rw [hrec_in b, hrec_unif b]
                  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have hFpos : (F.card : ℝ) ≠ 0 := by linarith
                  field_simp [hFpos]
                · change ∑ c : Fin q, -Real.log (1 - treeRec _ c) ≤ 1 + (2 * Real.log 2 - 1)
                  rw [sum_fin_eq_sum_filter_equiv F _ (fun c hc => by rw [hrec_out c hc]; simp)]
                  have hsum_eq : ∑ b : Fin F.card, -Real.log (1 - treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t) (eF b).1) =
                      ∑ b : Fin F.card, -Real.log (1 - 1 / (F.card : ℝ)) :=
                    Finset.sum_congr rfl fun b _ => by rw [hrec_in b, hrec_unif b]
                  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  linarith [uniform_ent_bound hF2]
              · intro t _
                -- Constant in s for ALL s ∈ ℝ because every child is pinned!
                refine ⟨fun _ => 0, ?_, ?_⟩
                · intro c
                  have hconst_fun : (fun s => interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) s c) =
                      fun _ => interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) t c := by
                    funext s
                    change treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) s) c =
                      treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t) c
                    congr 1; funext i a
                    have hiU : i ∉ U := fun h => by
                      have := Finset.card_pos.mpr ⟨i, h⟩; omega
                    have hne : pin i ≠ none := fun h => hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                    cases hpi : pin i with
                    | none => exact absurd hpi hne
                    | some c0 => rw [h_child_pin i c0 hpi s a, h_child_pin i c0 hpi t a]
                  rw [hconst_fun, mul_zero]
                  exact hasDerivAt_const t _
                · simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
                  have hdenom_pos : 0 < 2 - 2 * Real.log 2 := by linarith [zmax_le_99_div_256]
                  have hq_ge : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
                  have h1m_nn : 0 ≤ 1 - 1 / (10 * (q : ℝ)) := by
                    have : 1 / (10 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                    linarith
                  positivity
            · -- Active case: U.card ≥ 1 and F.card ≥ U.card + 2!
              have hd'_ge1 : 1 ≤ U.card := by omega
              set xi := Real.exp (((U.card : ℝ) + ∑ j : Fin U.card, ζ j) / ((F.card : ℝ) - 1))
              set cv := xi / ((F.card : ℝ) - 1)
              have hF3 : (3 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (by omega : 3 ≤ F.card)
              have hcv_pos : 0 < cv := div_pos (Real.exp_pos _) (by linarith)
              have hcv_le1 : cv ≤ 1 := cv_le_one hd'_ge1 hF_ge ζ hζ_hi
              set ζv := zDef cv
              have hζv_lo : 0 ≤ ζv := (zDef_pos hcv_pos).le
              have hζv_hi : ζv ≤ 2 * Real.log 2 - 1 := by
                dsimp only [ζv]; rw [← zDef_one]; exact zDef_mono hcv_pos (by norm_num) hcv_le1
              refine ⟨ζv, hζv_lo, hζv_hi, h0_eq, h1_eq, hcont_all, ?_, ?_⟩
              · intro t ht
                obtain ⟨_, _, hrec_out, hrec_in, _⟩ := hrest t ht
                let p' : Fin U.card → Fin F.card → ℝ :=
                  fun j b => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t (eF b).1
                have hp'_lo : ∀ j b, 0 ≤ p' j b := fun j b => ((hu_dom j t ht).1 (eF b).1).1
                have hp'_hi : ∀ j b, p' j b < 1 := fun j b => by linarith [((hu_dom j t ht).1 (eF b).1).2]
                have hp'_ent : ∀ j, ∑ b : Fin F.card, -Real.log (1 - p' j b) ≤ 1 + ζ j := fun j => by
                  have hle := sum_equiv_le_sum_univ F
                    (fun c => -Real.log (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c))
                    (fun c => by
                      have h1 : 0 < 1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c := by
                        linarith [((hu_dom j t ht).1 c).2]
                      have h2 : 1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c ≤ 1 := by
                        linarith [((hu_dom j t ht).1 c).1]
                      linarith [Real.log_nonpos h1.le h2])
                  exact le_trans hle (hu_dom j t ht).2.2
                obtain ⟨hg_pos, hg_sum, hg_mv, hmv_le, hg_ent, _⟩ :=
                  sharpened_marginal_and_diag_bound hd'_ge1 hF_ge ζ hζ_lo hζ_hi p' hp'_lo hp'_hi hp'_ent
                refine ⟨fun c => ?_, ?_, ?_⟩
                · by_cases hc : c ∈ F
                  · let b := eF.symm ⟨c, hc⟩
                    have hb : (eF b).1 = c := congrArg Subtype.val (eF.apply_symm_apply ⟨c, hc⟩)
                    change 0 ≤ treeRec _ c ∧ treeRec _ c ≤ 1 / 2
                    rw [← hb, hrec_in b]
                    exact ⟨(hg_pos b).le, le_trans (hg_mv b) hmv_le⟩
                  · change 0 ≤ treeRec _ c ∧ treeRec _ c ≤ 1 / 2
                    rw [hrec_out c hc]; norm_num
                · change ∑ c : Fin q, treeRec _ c = 1
                  rw [sum_fin_eq_sum_filter_equiv F _ hrec_out]
                  rw [Finset.sum_congr rfl fun b _ => hrec_in b]; exact hg_sum
                · change ∑ c : Fin q, -Real.log (1 - treeRec _ c) ≤ 1 + ζv
                  rw [sum_fin_eq_sum_filter_equiv F _ (fun c hc => by rw [hrec_out c hc]; simp)]
                  rw [Finset.sum_congr rfl fun b _ => by rw [hrec_in b]]; exact hg_ent
              · intro t ht
                have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
                obtain ⟨_, _, hrec_out, hrec_in, _⟩ := hrest t ht_cc
                -- Extract child velocity vectors at t
                choose vc hvc_deriv hvc_bound using fun j : Fin U.card => hu_vel j t ht
                let p' : Fin U.card → Fin F.card → ℝ :=
                  fun j b => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t (eF b).1
                let v' : Fin U.card → Fin F.card → ℝ := fun j b => vc j (eF b).1
                -- Define parent velocity vector vv : Fin q → ℝ
                let vv : Fin q → ℝ := fun c =>
                  if hc : c ∈ F then riemJacAction p' v' (eF.symm ⟨c, hc⟩) else 0
                have hp'_lo : ∀ j b, 0 ≤ p' j b := fun j b => ((hu_dom j t ht_cc).1 (eF b).1).1
                have hp'_hi : ∀ j b, p' j b < 1 := fun j b => by linarith [((hu_dom j t ht_cc).1 (eF b).1).2]
                have hp'_ent : ∀ j, ∑ b : Fin F.card, -Real.log (1 - p' j b) ≤ 1 + ζ j := fun j => by
                  have hle := sum_equiv_le_sum_univ F
                    (fun c => -Real.log (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c))
                    (fun c => by
                      have h1 : 0 < 1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c := by
                        linarith [((hu_dom j t ht_cc).1 c).2]
                      have h2 : 1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t c ≤ 1 := by
                        linarith [((hu_dom j t ht_cc).1 c).1]
                      linarith [Real.log_nonpos h1.le h2])
                  exact le_trans hle (hu_dom j t ht_cc).2.2
                obtain ⟨hg_pos, _, hg_mv, hmv_le, _, _⟩ :=
                  sharpened_marginal_and_diag_bound hd'_ge1 hF_ge ζ hζ_lo hζ_hi p' hp'_lo hp'_hi hp'_ent
                -- Global (all s : ℝ) reduction of the numerator & denominator of treeRec!
                have hprod_out_all : ∀ s : ℝ, ∀ c, c ∉ F →
                    ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s c) = 0 := by
                  intro s c hc
                  have hex : ∃ i : Fin d, pin i = some c := by
                    by_contra h; push Not at h
                    exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
                  obtain ⟨i, hi⟩ := hex
                  apply Finset.prod_eq_zero (Finset.mem_univ i)
                  rw [h_child_pin i c hi s c]; simp
                have hprod_in_all : ∀ s : ℝ, ∀ b : Fin F.card,
                    ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s (eF b).1) =
                    ∏ j : Fin U.card, (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1) := by
                  intro s b
                  have hcF : (eF b).1 ∈ F := (eF b).2
                  have h1 : ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s (eF b).1) =
                      ∏ i ∈ U, (1 - interpMarg L (sub₁ i) (sub₂ i) s (eF b).1) := by
                    symm; apply Finset.prod_subset (Finset.subset_univ U)
                    intro i _ hiU
                    have hne : pin i ≠ none := fun h => hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                    cases hpi : pin i with
                    | none => exact absurd hpi hne
                    | some a =>
                      have hne_ca : (eF b).1 ≠ a := fun h => (Finset.mem_filter.mp hcF).2 i (h ▸ hpi)
                      rw [h_child_pin i a hpi s (eF b).1]; simp [hne_ca]
                  rw [h1, ← Finset.prod_coe_sort U]
                  exact (Equiv.prod_comp eU (fun x : {i : Fin d // i ∈ U} =>
                    1 - interpMarg L (sub₁ x.1) (sub₂ x.1) s (eF b).1)).symm
                have hZ_all : ∀ s : ℝ,
                    (∑ c : Fin q, ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s c)) =
                    ∑ b : Fin F.card, ∏ j : Fin U.card,
                      (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1) := by
                  intro s
                  rw [sum_fin_eq_sum_filter_equiv F _ (hprod_out_all s)]
                  exact Finset.sum_congr rfl fun b _ => hprod_in_all s b
                -- Derivative of each u_b(s) and of Z(s) at s = t
                let uFn : Fin F.card → ℝ → ℝ := fun b s =>
                  ∏ j : Fin U.card, (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1)
                let sSlope : Fin F.card → ℝ := fun b =>
                  ∑ j : Fin U.card, Real.sqrt (p' j b) * v' j b
                have hu_deriv : ∀ b : Fin F.card, HasDerivAt (uFn b) (uFn b t * (-sSlope b)) t := by
                  intro b
                  exact hasDerivAt_prod_one_sub_riem Finset.univ
                    (fun j s => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1)
                    (fun j => v' j b) t fun j _ => hvc_deriv j (eF b).1
                have hZ_deriv : HasDerivAt (fun s => ∑ b : Fin F.card, uFn b s)
                    (∑ b : Fin F.card, uFn b t * (-sSlope b)) t :=
                  hasDerivAt_finset_sum' Finset.univ uFn _ t fun b _ => hu_deriv b
                have hZt_pos : 0 < ∑ b : Fin F.card, uFn b t := by
                  rw [← hZ_all t]; exact (hrest t ht_cc).2.2.2.2
                refine ⟨vv, ?_, ?_⟩
                · intro c
                  by_cases hc : c ∈ F
                  · let a : Fin F.card := eF.symm ⟨c, hc⟩
                    have ha : (eF a).1 = c := congrArg Subtype.val (eF.apply_symm_apply ⟨c, hc⟩)
                    have hfun_eq : (fun s => interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) s c) =
                        fun s => uFn a s / ∑ b : Fin F.card, uFn b s := by
                      funext s
                      change treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) s) c = _
                      unfold treeRec
                      rw [← ha, hprod_in_all s a, hZ_all s]
                    have hpt_eq : interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) t c =
                        treeRec p' a := by
                      change treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t) c = treeRec p' a
                      rw [← ha]; exact hrec_in a
                    have hvv_eq : vv c = riemJacAction p' v' a := by
                      dsimp only [vv]; simp only [hc, ↓reduceDIte]; rfl
                    rw [hfun_eq, hpt_eq, hvv_eq]
                    have hq_d := (hu_deriv a).div hZ_deriv hZt_pos.ne'
                    apply hq_d.congr_deriv
                    set g := treeRec p'
                    set Zt := ∑ b : Fin F.card, uFn b t
                    have hg_eq : ∀ b, uFn b t / Zt = g b := fun _ => rfl
                    have h1mga : 1 - g a ≠ 0 := by linarith [hg_mv a, hmv_le]
                    have hsum_g : ∑ b : Fin F.card, uFn b t * (-sSlope b) =
                        -(Zt * ∑ b : Fin F.card, g b * sSlope b) := by
                      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                      refine Finset.sum_congr rfl fun b _ => ?_
                      rw [← hg_eq b]; field_simp [hZt_pos.ne']
                    have hnum_simp : (uFn a t * (-sSlope a) * Zt - uFn a t * ∑ b : Fin F.card, uFn b t * (-sSlope b)) /
                        Zt ^ 2 = g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b) := by
                      rw [hsum_g, ← hg_eq a]
                      field_simp [hZt_pos.ne']; ring
                    rw [hnum_simp]
                    unfold riemJacAction
                    have hjac_simp : ∑ b : Fin F.card,
                        ((if a = b then (1 : ℝ) else 0) - Real.sqrt (g a * g b)) *
                          (Real.sqrt (g b) * sSlope b) =
                        Real.sqrt (g a) * (sSlope a - ∑ b : Fin F.card, g b * sSlope b) := by
                      have hpt : ∀ b : Fin F.card,
                          ((if a = b then (1 : ℝ) else 0) - Real.sqrt (g a * g b)) *
                            (Real.sqrt (g b) * sSlope b) =
                          (if a = b then Real.sqrt (g b) * sSlope b else 0) -
                          Real.sqrt (g a) * (g b * sSlope b) := by
                        intro b
                        rw [Real.sqrt_mul (hg_pos a).le]
                        have hsqb : Real.sqrt (g b) * Real.sqrt (g b) = g b :=
                          Real.mul_self_sqrt (hg_pos b).le
                        split_ifs
                        · calc (1 - Real.sqrt (g a) * Real.sqrt (g b)) * (Real.sqrt (g b) * sSlope b)
                              = Real.sqrt (g b) * sSlope b - Real.sqrt (g a) * ((Real.sqrt (g b) * Real.sqrt (g b)) * sSlope b) := by ring
                            _ = Real.sqrt (g b) * sSlope b - Real.sqrt (g a) * (g b * sSlope b) := by rw [hsqb]
                        · calc (0 - Real.sqrt (g a) * Real.sqrt (g b)) * (Real.sqrt (g b) * sSlope b)
                              = 0 - Real.sqrt (g a) * ((Real.sqrt (g b) * Real.sqrt (g b)) * sSlope b) := by ring
                            _ = 0 - Real.sqrt (g a) * (g b * sSlope b) := by rw [hsqb]
                      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
                        ite_true, ← Finset.mul_sum]
                      ring
                    change _ = Real.sqrt (g a) * (1 - g a) *
                      (-(1 / (1 - g a)) * ∑ b : Fin F.card,
                        ((if a = b then (1 : ℝ) else 0) - Real.sqrt (g a * g b)) *
                          (Real.sqrt (g b) * sSlope b))
                    rw [hjac_simp]
                    have hsqa : Real.sqrt (g a) * Real.sqrt (g a) = g a := Real.mul_self_sqrt (hg_pos a).le
                    field_simp [h1mga]
                    calc g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b)
                        = -(g a * (sSlope a - ∑ b : Fin F.card, g b * sSlope b)) := by ring
                      _ = -(Real.sqrt (g a) * Real.sqrt (g a) * (sSlope a - ∑ b : Fin F.card, g b * sSlope b)) := by rw [hsqa]
                      _ = _ := by ring
                  · have hfun0 : (fun s => interpMarg (L + 1) (.pin d ch none sub₁) (.pin d ch none sub₂) s c) =
                        fun _ => 0 := by
                      funext s
                      change treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) s) c = 0
                      unfold treeRec; rw [hprod_out_all s c hc, zero_div]
                    rw [hfun0]
                    have hvv0 : vv c = 0 := by dsimp only [vv]; simp only [hc, ↓reduceDIte]
                    rw [hvv0, mul_zero]
                    exact hasDerivAt_const t 0
                · -- Weighted L² contraction via `tree_jacobian_contraction`!
                  set M_L := (128 / (2 - 2 * Real.log 2)) * (1 - 1 / (10 * (q : ℝ))) ^ L
                  have hM_child : ∀ j : Fin U.card,
                      (1 / (1 - ζ j)) * (∑ b : Fin F.card, v' j b ^ 2) ≤ M_L := by
                    intro j
                    have h1mζ_pos : 0 < 1 - ζ j := by linarith [hζ_hi j, zmax_le_99_div_256]
                    have hsum_le : ∑ b : Fin F.card, v' j b ^ 2 ≤ ∑ c : Fin q, vc j c ^ 2 :=
                      sum_equiv_le_sum_univ F (fun c => vc j c ^ 2) (fun c => sq_nonneg _)
                    have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr h1mζ_pos.le)
                    exact le_trans hmul (hvc_bound j)
                  have hjac_con := tree_jacobian_contraction hd'_ge1 hF_ge ζ hζ_lo hζ_hi
                    p' hp'_lo hp'_hi hp'_ent v' M_L hM_child
                  have hvv_sum : ∑ c : Fin q, vv c ^ 2 = ∑ b : Fin F.card, riemJacAction p' v' b ^ 2 := by
                    rw [sum_fin_eq_sum_filter_equiv F (fun c => vv c ^ 2) (fun c hc => by
                      dsimp only [vv]; simp only [hc, ↓reduceDIte]; norm_num)]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    dsimp only [vv]
                    split_ifs with hmem
                    · congr 2; exact eF.symm_apply_apply b
                    · exact absurd (eF b).2 hmem
                  rw [hvv_sum]
                  have hF_le_q : (F.card : ℝ) ≤ (q : ℝ) := by
                    have h1 : F.card ≤ q := by
                      have := Finset.card_le_univ F
                      simpa [Fintype.card_fin] using this
                    exact_mod_cast h1
                  have hrate_le : 1 - 1 / (10 * (F.card : ℝ)) ≤ 1 - 1 / (10 * (q : ℝ)) := by
                    have hinv := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 10 * (F.card : ℝ))
                      (by linarith : 10 * (F.card : ℝ) ≤ 10 * (q : ℝ))
                    linarith
                  have hML_nn : 0 ≤ M_L := by
                    have hdenom_pos : 0 < 2 - 2 * Real.log 2 := by linarith [zmax_le_99_div_256]
                    have hq_ge : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
                    have h1m_nn : 0 ≤ 1 - 1 / (10 * (q : ℝ)) := by
                      have : 1 / (10 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                      linarith
                    positivity
                  have hstep := le_trans hjac_con (mul_le_mul_of_nonneg_right hrate_le hML_nn)
                  have hrhs_eq : (1 - 1 / (10 * (q : ℝ))) * M_L =
                      (128 / (2 - 2 * Real.log 2)) * (1 - 1 / (10 * (q : ℝ))) ^ (L + 1) := by
                    dsimp only [M_L]; rw [pow_succ]; ring
                  linarith

/-- **Theorem 2 (Exact Strong Spatial Mixing on All Finite Trees at `q ≥ Δ + 1`):**
For EVERY maximum degree `Δ ≥ 2`, EVERY number of colors `q ≥ Δ + 1`, EVERY finite rooted
tree `T` of maximum degree at most `Δ`, EVERY distance `r : ℕ`, and EVERY two extendible
pinnings `τ₁, τ₂` on `T` that agree on all vertices at graph distance `< r` from the root:
the total-variation distance between the exact Gibbs root marginal distributions decays
exponentially with optimal rate `Ω(1 / q)`:
`(1 / 2) * ∑_c |μ_{T, root}^{τ₁}(c) - μ_{T, root}^{τ₂}(c)| ≤ 12 * Δ * (√(1 - 1 / (10 * q))) ^ (r - 2)`. -/
theorem tree_strong_spatial_mixing {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q)
    (T : FinTree) (hT : T.degBound Δ) (r : ℕ)
    (τ₁ τ₂ : Pinning q T) (hZ₁ : 0 < treeZ τ₁) (hZ₂ : 0 < treeZ τ₂)
    (hagree : AgreeBelow r τ₁ τ₂) :
    (1 / 2 : ℝ) * ∑ c : Fin q, |treeMarg τ₁ c - treeMarg τ₂ c| ≤
      12 * (Δ : ℝ) * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ (r - 2) := by
  have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  by_cases hr2 : r < 2
  · have hsub0 : r - 2 = 0 := by omega
    rw [hsub0, pow_zero, mul_one]
    have htv_le1 : (1 / 2 : ℝ) * ∑ c : Fin q, |treeMarg τ₁ c - treeMarg τ₂ c| ≤ 1 := by
      have hpt : ∀ c : Fin q, |treeMarg τ₁ c - treeMarg τ₂ c| ≤ treeMarg τ₁ c + treeMarg τ₂ c := by
        intro c
        have h1 := treeMarg_nonneg hZ₁ c
        have h2 := treeMarg_nonneg hZ₂ c
        rw [abs_le]; constructor <;> linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hpt c
      rw [Finset.sum_add_distrib, treeMarg_sum_one hZ₁, treeMarg_sum_one hZ₂] at hsum
      linarith
    linarith
  · push Not at hr2
    set L : ℕ := r - 2
    have hr_eq : r = L + 2 := by omega
    rw [hr_eq] at hagree
    cases T with
    | node d ch =>
      cases τ₁ with
      | pin _ _ c₁ sub₁ =>
        cases τ₂ with
        | pin _ _ c₂ sub₂ =>
          obtain ⟨hc_eq, hsub_ag⟩ := hagree
          subst hc_eq
          cases c₁ with
          | some c₀ =>
            have heq : ∀ c, treeMarg (.pin d ch (some c₀) sub₁) c =
                treeMarg (.pin d ch (some c₀) sub₂) c := fun c => by
              rw [treeMarg_pinned hZ₁ c, treeMarg_pinned hZ₂ c]
            simp_rw [heq, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
            positivity
          | none =>
            obtain ⟨hd_le, hch_bd⟩ := hT
            have hZi₁ : ∀ i : Fin d, 0 < treeZ (sub₁ i) := fun i => treeZ_child_pos hZ₁ i
            have hZi₂ : ∀ i : Fin d, 0 < treeZ (sub₂ i) := fun i => treeZ_child_pos hZ₂ i
            have hsub_pin_eq : ∀ i : Fin d, rootPin (sub₁ i) = rootPin (sub₂ i) :=
              fun i => rootPin_eq_of_agreeBelow_succ (hsub_ag i)
            let pin : Fin d → Option (Fin q) := fun i => rootPin (sub₁ i)
            let U := Finset.univ.filter fun i : Fin d => pin i = none
            let F := Finset.univ.filter fun c : Fin q => ∀ i : Fin d, pin i ≠ some c
            have hcard_ge := card_availColors_ge pin
            change q + U.card ≤ F.card + d at hcard_ge
            have hF_ge : U.card + 1 ≤ F.card := by omega
            have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
            let eU : Fin U.card ≃ {i : Fin d // i ∈ U} := U.equivFin.symm
            let eF : Fin F.card ≃ {c : Fin q // c ∈ F} := F.equivFin.symm
            -- Apply nonroot_interp_bounds to every child of the root!
            have hih_all : ∀ i : Fin d,
                (∀ c₀, pin i = some c₀ → ∀ t c, interpMarg L (sub₁ i) (sub₂ i) t c = if c = c₀ then 1 else 0) ∧
                (pin i = none → _) :=
              fun i => nonroot_interp_bounds hΔ hq L (hch_bd i) (sub₁ i) (sub₂ i) (hZi₁ i) (hZi₂ i) (hsub_ag i)
            have h_child_pin : ∀ i a, pin i = some a → ∀ t c,
                interpMarg L (sub₁ i) (sub₂ i) t c = if c = a then 1 else 0 :=
              fun i a hi => (hih_all i).1 a hi
            choose ζ hζ_lo hζ_hi _hu0 _hu1 _hu_cont hu_dom hu_vel using fun j : Fin U.card =>
              (hih_all (eU j).1).2 (Finset.mem_filter.mp (eU j).2).2
            -- Root curve g_r(t) = treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t)
            let gR : ℝ → Fin q → ℝ := fun t c =>
              treeRec (fun i => interpMarg L (sub₁ i) (sub₂ i) t) c
            have hall0 : ∀ i c, interpMarg L (sub₁ i) (sub₂ i) 0 c = treeMarg (sub₁ i) c := by
              intro i c
              by_cases hi : i ∈ U
              · obtain ⟨_, _, _, h0i, _, _, _, _⟩ := (hih_all i).2 (Finset.mem_filter.mp hi).2
                exact h0i c
              · have hne : pin i ≠ none := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                cases hpi : pin i with
                | none => exact absurd hpi hne
                | some a =>
                  rw [h_child_pin i a hpi 0 c]
                  exact (treeMarg_eq_of_rootPin_some (hZi₁ i) hpi c).symm
            have hall1 : ∀ i c, interpMarg L (sub₁ i) (sub₂ i) 1 c = treeMarg (sub₂ i) c := by
              intro i c
              by_cases hi : i ∈ U
              · obtain ⟨_, _, _, _, h1i, _, _, _⟩ := (hih_all i).2 (Finset.mem_filter.mp hi).2
                exact h1i c
              · have hne : pin i ≠ none := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                cases hpi : pin i with
                | none => exact absurd hpi hne
                | some a =>
                  rw [h_child_pin i a hpi 1 c]
                  have hpi2 : rootPin (sub₂ i) = some a := (hsub_pin_eq i).symm.trans hpi
                  exact (treeMarg_eq_of_rootPin_some (hZi₂ i) hpi2 c).symm
            have hgR0 : ∀ c, gR 0 c = treeMarg (.pin d ch none sub₁) c := fun c => by
              rw [treeMarg_unpinned_eq_treeRec hZ₁ c]
              dsimp only [gR]
              have hfun : (fun i => interpMarg L (sub₁ i) (sub₂ i) 0) = (fun i => treeMarg (sub₁ i)) := by
                funext i c'; exact hall0 i c'
              rw [hfun]
            have hgR1 : ∀ c, gR 1 c = treeMarg (.pin d ch none sub₂) c := fun c => by
              rw [treeMarg_unpinned_eq_treeRec hZ₂ c]
              dsimp only [gR]
              have hfun : (fun i => interpMarg L (sub₁ i) (sub₂ i) 1) = (fun i => treeMarg (sub₂ i)) := by
                funext i c'; exact hall1 i c'
              rw [hfun]
            have hrest : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                let p := fun i => interpMarg L (sub₁ i) (sub₂ i) t
                let p' : Fin U.card → Fin F.card → ℝ := fun j b => p (eU j).1 (eF b).1
                (∀ c, c ∉ F → ∏ i : Fin d, (1 - p i c) = 0) ∧
                (∀ c ∈ F, ∏ i : Fin d, (1 - p i c) = ∏ i ∈ U, (1 - p i c)) ∧
                (∀ c, c ∉ F → treeRec p c = 0) ∧
                (∀ b : Fin F.card, treeRec p (eF b).1 = treeRec p' b) ∧
                (0 < ∑ c : Fin q, ∏ i : Fin d, (1 - p i c)) := by
              intro t ht
              refine treeRec_restrict pin (fun i => interpMarg L (sub₁ i) (sub₂ i) t)
                (fun i a hi c => h_child_pin i a hi t c) ?_ hF_ne
              intro i hi c _
              have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              let j := eU.symm ⟨i, hiU⟩
              have hj : (eU j).1 = i := congrArg Subtype.val (eU.apply_symm_apply ⟨i, hiU⟩)
              have hle := ((hu_dom j t ht).1 c).2
              rw [hj] at hle; linarith
            -- Continuity of gR on [0, 1]
            have hgR_cont : ∀ c, ContinuousOn (fun t => gR t c) (Set.Icc 0 1) := by
              intro c
              have hchild_cont : ∀ i : Fin d, ∀ a : Fin q,
                  ContinuousOn (fun t => 1 - interpMarg L (sub₁ i) (sub₂ i) t a) (Set.Icc 0 1) := by
                intro i a
                by_cases hi : i ∈ U
                · obtain ⟨_, _, _, _, _, hconti, _, _⟩ := (hih_all i).2 (Finset.mem_filter.mp hi).2
                  exact continuousOn_const.sub (hconti a)
                · have hne : pin i ≠ none := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                  cases hpi : pin i with
                  | none => exact absurd hpi hne
                  | some c0 =>
                    have hcst : (fun t => 1 - interpMarg L (sub₁ i) (sub₂ i) t a) =
                        fun _ => 1 - (if a = c0 then (1 : ℝ) else 0) := by
                      funext t; rw [h_child_pin i c0 hpi t a]
                    rw [hcst]; exact continuousOn_const
              have hnum_cont := continuousOn_finset_prod' Finset.univ _ _ fun i _ => hchild_cont i c
              have hden_cont := continuousOn_finset_sum' Finset.univ _ _ fun a _ =>
                continuousOn_finset_prod' Finset.univ _ _ fun i _ => hchild_cont i a
              exact hnum_cont.div hden_cont fun t ht => (hrest t ht).2.2.2.2.ne'
            -- Sign-weighted scalar functional G(t) = (1/2) * ∑ c, σ c * gR t c
            let σ : Fin q → ℝ := fun c =>
              if treeMarg (.pin d ch none sub₁) c ≤ treeMarg (.pin d ch none sub₂) c then 1 else -1
            let G : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∑ c : Fin q, σ c * gR t c
            have hG_diff : G 1 - G 0 = (1 / 2 : ℝ) * ∑ c : Fin q,
                |treeMarg (.pin d ch none sub₁) c - treeMarg (.pin d ch none sub₂) c| := by
              dsimp only [G]
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun c _ => ?_
              rw [hgR0 c, hgR1 c]
              dsimp only [σ]
              split_ifs with hle
              · rw [abs_of_nonpos (by linarith)]; ring
              · push Not at hle; rw [abs_of_pos (by linarith)]; ring
            have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
              continuousOn_const.mul (continuousOn_finset_sum' Finset.univ _ _ fun c _ =>
                continuousOn_const.mul (hgR_cont c))
            -- Pointwise derivative bound of G on (0, 1)!
            have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
                ∃ gp : ℝ, HasDerivAt G gp t ∧
                  gp ≤ 12 * (Δ : ℝ) * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ L := by
              intro t ht
              have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
              choose vc hvc_deriv hvc_bound using fun j : Fin U.card => hu_vel j t ht
              let p' : Fin U.card → Fin F.card → ℝ :=
                fun j b => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) t (eF b).1
              let v' : Fin U.card → Fin F.card → ℝ := fun j b => vc j (eF b).1
              have hprod_out_all : ∀ s : ℝ, ∀ c, c ∉ F →
                  ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s c) = 0 := by
                intro s c hc
                have hex : ∃ i : Fin d, pin i = some c := by
                  by_contra h; push Not at h
                  exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
                obtain ⟨i, hi⟩ := hex
                apply Finset.prod_eq_zero (Finset.mem_univ i)
                rw [h_child_pin i c hi s c]; simp
              have hprod_in_all : ∀ s : ℝ, ∀ b : Fin F.card,
                  ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s (eF b).1) =
                  ∏ j : Fin U.card, (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1) := by
                intro s b
                have hcF : (eF b).1 ∈ F := (eF b).2
                have h1 : ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s (eF b).1) =
                    ∏ i ∈ U, (1 - interpMarg L (sub₁ i) (sub₂ i) s (eF b).1) := by
                  symm; apply Finset.prod_subset (Finset.subset_univ U)
                  intro i _ hiU
                  have hne : pin i ≠ none := fun h => hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                  cases hpi : pin i with
                  | none => exact absurd hpi hne
                  | some a =>
                    have hne_ca : (eF b).1 ≠ a := fun h => (Finset.mem_filter.mp hcF).2 i (h ▸ hpi)
                    rw [h_child_pin i a hpi s (eF b).1]; simp [hne_ca]
                rw [h1, ← Finset.prod_coe_sort U]
                exact (Equiv.prod_comp eU (fun x : {i : Fin d // i ∈ U} =>
                  1 - interpMarg L (sub₁ x.1) (sub₂ x.1) s (eF b).1)).symm
              have hZ_all : ∀ s : ℝ,
                  (∑ c : Fin q, ∏ i : Fin d, (1 - interpMarg L (sub₁ i) (sub₂ i) s c)) =
                  ∑ b : Fin F.card, ∏ j : Fin U.card,
                    (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1) := by
                intro s
                rw [sum_fin_eq_sum_filter_equiv F _ (hprod_out_all s)]
                exact Finset.sum_congr rfl fun b _ => hprod_in_all s b
              let uFn : Fin F.card → ℝ → ℝ := fun b s =>
                ∏ j : Fin U.card, (1 - interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1)
              let sSlope : Fin F.card → ℝ := fun b =>
                ∑ j : Fin U.card, Real.sqrt (p' j b) * v' j b
              have hu_deriv : ∀ b : Fin F.card, HasDerivAt (uFn b) (uFn b t * (-sSlope b)) t := fun b =>
                hasDerivAt_prod_one_sub_riem Finset.univ
                  (fun j s => interpMarg L (sub₁ (eU j).1) (sub₂ (eU j).1) s (eF b).1)
                  (fun j => v' j b) t fun j _ => hvc_deriv j (eF b).1
              have hZ_deriv := hasDerivAt_finset_sum' Finset.univ uFn _ t fun b _ => hu_deriv b
              have hZt_pos : 0 < ∑ b : Fin F.card, uFn b t := by
                rw [← hZ_all t]; exact (hrest t ht_cc).2.2.2.2
              set g := treeRec p'
              set Zt := ∑ b : Fin F.card, uFn b t
              have hg_pos : ∀ b : Fin F.card, 0 < g b := fun b => by
                apply div_pos _ hZt_pos
                apply Finset.prod_pos; intro j _
                linarith [((hu_dom j t ht_cc).1 (eF b).1).2]
              have hg_sum : ∑ b : Fin F.card, g b = 1 := by
                unfold g treeRec; rw [← Finset.sum_div]; exact div_self hZt_pos.ne'
              let gpVec : Fin q → ℝ := fun c =>
                if hc : c ∈ F then
                  let a := eF.symm ⟨c, hc⟩
                  g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b)
                else 0
              have hgR_d : ∀ c : Fin q, HasDerivAt (fun s => gR s c) (gpVec c) t := by
                intro c
                by_cases hc : c ∈ F
                · let a := eF.symm ⟨c, hc⟩
                  have ha : (eF a).1 = c := congrArg Subtype.val (eF.apply_symm_apply ⟨c, hc⟩)
                  have hfun_eq : (fun s => gR s c) = fun s => uFn a s / ∑ b : Fin F.card, uFn b s := by
                    funext s; dsimp only [gR]; unfold treeRec
                    rw [← ha, hprod_in_all s a, hZ_all s]
                  rw [hfun_eq]
                  have hgp_eq : gpVec c = g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b) := by
                    dsimp only [gpVec]; simp only [hc, ↓reduceDIte]; rfl
                  rw [hgp_eq]
                  apply ((hu_deriv a).div hZ_deriv hZt_pos.ne').congr_deriv
                  have hg_eq : ∀ b, uFn b t / Zt = g b := fun _ => rfl
                  have hsum_g : ∑ b : Fin F.card, uFn b t * (-sSlope b) =
                      -(Zt * ∑ b : Fin F.card, g b * sSlope b) := by
                    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [← hg_eq b]; field_simp [hZt_pos.ne']
                  change (uFn a t * (-sSlope a) * Zt - uFn a t * ∑ b : Fin F.card, uFn b t * (-sSlope b)) /
                      Zt ^ 2 = _
                  rw [hsum_g, ← hg_eq a]
                  field_simp [hZt_pos.ne']; ring
                · have hfun0 : (fun s => gR s c) = fun _ => 0 := by
                    funext s; dsimp only [gR]; unfold treeRec
                    rw [hprod_out_all s c hc, zero_div]
                  have hgp0 : gpVec c = 0 := by dsimp only [gpVec]; simp only [hc, ↓reduceDIte]
                  rw [hfun0, hgp0]; exact hasDerivAt_const t 0
              have hGd : HasDerivAt G ((1 / 2 : ℝ) * ∑ c : Fin q, σ c * gpVec c) t :=
                (hasDerivAt_finset_sum' Finset.univ (fun c s => σ c * gR s c)
                  (fun c => σ c * gpVec c) t fun c _ => (hgR_d c).const_mul (σ c)).const_mul (1 / 2 : ℝ)
              refine ⟨(1 / 2 : ℝ) * ∑ c : Fin q, σ c * gpVec c, hGd, ?_⟩
              -- Step A: (1/2) * ∑ σ c * gpVec c ≤ ∑_{b : Fin F.card} g b * |sSlope b|
              have hstepA : (1 / 2 : ℝ) * ∑ c : Fin q, σ c * gpVec c ≤
                  ∑ b : Fin F.card, g b * |sSlope b| := by
                have h1 : ∑ c : Fin q, σ c * gpVec c ≤ ∑ c : Fin q, |gpVec c| := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  dsimp only [σ]; split_ifs
                  · rw [one_mul]; exact le_abs_self _
                  · rw [neg_one_mul]; exact neg_le_abs _
                have h2 : ∑ c : Fin q, |gpVec c| =
                    ∑ a : Fin F.card, |g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b)| := by
                  rw [sum_fin_eq_sum_filter_equiv F (fun c => |gpVec c|) (fun c hc => by
                    dsimp only [gpVec]; simp only [hc, ↓reduceDIte]; simp)]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  dsimp only [gpVec]
                  split_ifs with hmem
                  · have hEq : eF.symm ⟨(eF a).1, hmem⟩ = a := eF.symm_apply_apply a
                    change |g (eF.symm ⟨(eF a).1, hmem⟩) * (-sSlope (eF.symm ⟨(eF a).1, hmem⟩) + ∑ b, g b * sSlope b)| = _
                    rw [hEq]
                  · exact absurd (eF a).2 hmem
                have h3 : ∑ a : Fin F.card, |g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b)| ≤
                    2 * ∑ b : Fin F.card, g b * |sSlope b| := by
                  have hpt : ∀ a : Fin F.card,
                      |g a * (-sSlope a + ∑ b : Fin F.card, g b * sSlope b)| ≤
                      g a * |sSlope a| + g a * (∑ b : Fin F.card, g b * |sSlope b|) := by
                    intro a
                    rw [abs_mul, abs_of_pos (hg_pos a)]
                    have htri1 := abs_add_le (-sSlope a) (∑ b : Fin F.card, g b * sSlope b)
                    rw [abs_neg] at htri1
                    have htri2 : |∑ b : Fin F.card, g b * sSlope b| ≤
                        ∑ b : Fin F.card, g b * |sSlope b| := by
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                      refine Finset.sum_le_sum fun b _ => ?_
                      rw [abs_mul, abs_of_pos (hg_pos b)]
                    have htri := le_trans htri1 (add_le_add le_rfl htri2)
                    have hmul := mul_le_mul_of_nonneg_left htri (hg_pos a).le
                    linarith
                  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hpt a
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hg_sum, one_mul] at hsum
                  linarith
                linarith
              -- Step B: ∑ b, g b * |sSlope b| ≤ ∑ j : Fin U.card, (1 / √2) * √(∑ b, v' j b ^ 2)
              have hstepB : ∑ b : Fin F.card, g b * |sSlope b| ≤
                  ∑ j : Fin U.card, Real.sqrt ((1 / 2 : ℝ) * ∑ c : Fin q, vc j c ^ 2) := by
                have hpt_b : ∀ b : Fin F.card, g b * |sSlope b| ≤
                    ∑ j : Fin U.card, (g b * Real.sqrt (p' j b)) * |v' j b| := by
                  intro b
                  have htri : |sSlope b| ≤ ∑ j : Fin U.card, Real.sqrt (p' j b) * |v' j b| := by
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                  have hmul := mul_le_mul_of_nonneg_left htri (hg_pos b).le
                  rw [Finset.mul_sum] at hmul
                  simpa only [mul_assoc] using hmul
                have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun b _ => hpt_b b
                rw [Finset.sum_comm] at hsum1
                refine le_trans hsum1 (Finset.sum_le_sum fun j _ => ?_)
                have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
                  (fun b : Fin F.card => g b * Real.sqrt (p' j b)) (fun b : Fin F.card => |v' j b|)
                have hsq1 : ∑ b : Fin F.card, (g b * Real.sqrt (p' j b)) ^ 2 ≤ 1 / 2 := by
                  have hpt : ∀ b : Fin F.card, (g b * Real.sqrt (p' j b)) ^ 2 ≤ (1 / 2) * g b := by
                    intro b
                    rw [mul_pow, Real.sq_sqrt ((hu_dom j t ht_cc).1 (eF b).1).1]
                    have hp_le := ((hu_dom j t ht_cc).1 (eF b).1).2
                    have hg_le1 : g b ≤ 1 := by
                      have := Finset.single_le_sum (fun x _ => (hg_pos x).le) (Finset.mem_univ b)
                      linarith
                    nlinarith [hg_pos b]
                  have hs := Finset.sum_le_sum (s := Finset.univ) fun b _ => hpt b
                  rw [← Finset.mul_sum, hg_sum, mul_one] at hs
                  exact hs
                have hsq2 : ∑ b : Fin F.card, |v' j b| ^ 2 ≤ ∑ c : Fin q, vc j c ^ 2 := by
                  simp_rw [sq_abs]
                  exact sum_equiv_le_sum_univ F (fun c => vc j c ^ 2) (fun c => sq_nonneg _)
                have hprod_le : (∑ b : Fin F.card, (g b * Real.sqrt (p' j b)) * |v' j b|) ^ 2 ≤
                    (1 / 2 : ℝ) * ∑ c : Fin q, vc j c ^ 2 := by
                  have hnn1 : 0 ≤ ∑ b : Fin F.card, |v' j b| ^ 2 :=
                    Finset.sum_nonneg fun b _ => sq_nonneg _
                  exact le_trans hcs (mul_le_mul hsq1 hsq2 hnn1 (by norm_num))
                have hlhs_nn : 0 ≤ ∑ b : Fin F.card, (g b * Real.sqrt (p' j b)) * |v' j b| :=
                  Finset.sum_nonneg fun b _ =>
                    mul_nonneg (mul_nonneg (hg_pos b).le (Real.sqrt_nonneg _)) (abs_nonneg _)
                rw [← Real.sqrt_sq hlhs_nn]
                exact Real.sqrt_le_sqrt hprod_le
              -- Step C: Bound each child term ≤ 12 * (√(1 - 1 / (10 * q))) ^ L!
              have hstepC : ∀ j : Fin U.card,
                  Real.sqrt ((1 / 2 : ℝ) * ∑ c : Fin q, vc j c ^ 2) ≤
                    12 * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ L := by
                intro j
                have h1mζ_pos : 0 < 1 - ζ j := by linarith [hζ_hi j, zmax_le_99_div_256]
                have h1mζ_le1 : 1 - ζ j ≤ 1 := by linarith [hζ_lo j]
                have hv_le : ∑ c : Fin q, vc j c ^ 2 ≤
                    (128 / (2 - 2 * Real.log 2)) * (1 - 1 / (10 * (q : ℝ))) ^ L := by
                  have h1 := mul_le_mul_of_nonneg_left (hvc_bound j) h1mζ_pos.le
                  rw [← mul_assoc, mul_one_div_cancel h1mζ_pos.ne', one_mul] at h1
                  have hML_nn : 0 ≤ (128 / (2 - 2 * Real.log 2)) * (1 - 1 / (10 * (q : ℝ))) ^ L := by
                    have hdenom_pos : 0 < 2 - 2 * Real.log 2 := by linarith [zmax_le_99_div_256]
                    have hq_ge : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
                    have h1m_nn : 0 ≤ 1 - 1 / (10 * (q : ℝ)) := by
                      have : 1 / (10 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                      linarith
                    positivity
                  nlinarith
                have hcoef_le : (1 / 2 : ℝ) * (128 / (2 - 2 * Real.log 2)) ≤ 144 := by
                  have h2m : (1 / 2 : ℝ) ≤ 2 - 2 * Real.log 2 := by linarith [zmax_le_99_div_256]
                  have h2m_pos : 0 < 2 - 2 * Real.log 2 := by linarith
                  rw [show (1 / 2 : ℝ) * (128 / (2 - 2 * Real.log 2)) = 64 / (2 - 2 * Real.log 2) by ring]
                  rw [div_le_iff₀ h2m_pos]; linarith
                have hq_ge : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
                have h1m_nn : 0 ≤ 1 - 1 / (10 * (q : ℝ)) := by
                  have : 1 / (10 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                  linarith
                have hinner : (1 / 2 : ℝ) * ∑ c : Fin q, vc j c ^ 2 ≤
                    (12 * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ L) ^ 2 := by
                  have hsq_rhs : (12 * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ L) ^ 2 =
                      144 * (1 - 1 / (10 * (q : ℝ))) ^ L := by
                    rw [mul_pow, ← pow_mul, mul_comm L 2, pow_mul, Real.sq_sqrt h1m_nn]; norm_num
                  rw [hsq_rhs]
                  have h1 := mul_le_mul_of_nonneg_left hv_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  have h2 := mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg h1m_nn L)
                  linarith
                have hrhs_nn : 0 ≤ 12 * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ L := by positivity
                rw [← Real.sqrt_sq hrhs_nn]
                exact Real.sqrt_le_sqrt hinner
              have hsumC := Finset.sum_le_sum (s := Finset.univ) fun j _ => hstepC j
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumC
              have hU_le_Δ : (U.card : ℝ) ≤ (Δ : ℝ) := by
                have hU_le_d : U.card ≤ d := by
                  have := Finset.card_le_univ U
                  simpa [Fintype.card_fin] using this
                have : U.card ≤ Δ := le_trans hU_le_d hd_le
                exact_mod_cast this
              have hrhs_nn : 0 ≤ 12 * (Real.sqrt (1 - 1 / (10 * (q : ℝ)))) ^ L := by positivity
              have hstepD := mul_le_mul_of_nonneg_right hU_le_Δ hrhs_nn
              linarith
            -- Apply 1D Mean Value Theorem on [0, 1]!
            choose gp hgp_deriv hgp_le using fun x : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1} =>
              hG_deriv x.1 x.2
            have hmvt := exists_hasDerivAt_eq_slope G (fun t =>
              if ht : t ∈ Set.Ioo (0 : ℝ) 1 then gp ⟨t, ht⟩ else 0)
              (by norm_num : (0 : ℝ) < 1) hG_cont
              (fun t ht => by simp only [ht, ↓reduceDIte]; exact hgp_deriv ⟨t, ht⟩)
            obtain ⟨t₀, ht₀, hslope⟩ := hmvt
            simp only [ht₀, ↓reduceDIte, sub_zero, div_one] at hslope
            rw [← hG_diff, ← hslope]
            exact hgp_le ⟨t₀, ht₀⟩

end PC1542
