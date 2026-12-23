import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real inequalities for the finite scale schedules

These lemmas concern only the inequalities between exponents. The Ramsey
hypotheses and the passage to graphs of sufficiently large order are separate.
-/

namespace CliqueTest

/-- Two restriction steps with starting loss s. -/
def TwoSteps (r s x y z : ℝ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧
  s + r * y < x ∧ s + r * y + r * z < y ∧
  (1 + r) * (1 - z) < 1 - (s + r * y + r * z)

/-- Three restriction steps with starting loss zero. -/
def ThreeSteps (r w x y z : ℝ) : Prop :=
  0 < w ∧ w < x ∧ x < y ∧ y < z ∧ z < 1 ∧
  r * x < w ∧ r * x + r * y < x ∧ r * x + r * y + r * z < y ∧
  (1 + r) * (1 - z) < 1 - (r * x + r * y + r * z)

/-- A fixed exponent strictly above 4/3 for both schedules. -/
theorem general_scales :
    (1 / 3 : ℝ) < 167 / 500 ∧
    (62 / 1000 : ℝ) < 1 / 16 ∧ (184 / 1000 : ℝ) < 3 / 16 ∧
    ThreeSteps (167 / 500) (62 / 1000) (184 / 1000) (360 / 1000) (530 / 1000) ∧
    TwoSteps (167 / 500) (1 / 16) (184 / 1000) (360 / 1000) (530 / 1000) := by
  norm_num [ThreeSteps, TwoSteps]

/-- Pick epsilon explicitly instead of appealing to continuity. -/
theorem bipartite_scales {r : ℝ} (low : 3869 / 10000 ≤ r)
    (margin : 0 < 1 - r - r^2 - 8 * r^3) :
    ∃ x y z, x < 1 / 8 ∧ TwoSteps r 0 x y z := by
  have hr : 0 < r := by linarith
  have hr2 : 0 < r^2 := pow_pos hr _
  have hr3 : 0 < r^3 := pow_pos hr _
  have top : r < 2 / 5 := by
    by_contra! h
    have hh : 0 ≤ (r - 2 / 5) * (r^2 + 2 / 5 * r + 4 / 25) :=
      mul_nonneg (sub_nonneg.mpr h) (by linarith)
    nlinarith
  let e := (1 - r - r^2 - 8 * r^3) / 128
  let x := 1 / 8 - e
  let y := (x - e) / r
  let z := (y - r * y - e) / r
  have he : 128 * e = 1 - r - r^2 - 8 * r^3 := by unfold e; ring
  have ep : 0 < e := by linarith
  have es : e < 1 / 128 := by linarith
  have hx : x = 1 / 8 - e := rfl
  have hy : r * y = x - e := mul_div_cancel₀ _ hr.ne'
  have hz : r * z = y - r * y - e := mul_div_cancel₀ _ hr.ne'
  have ylow : 1 / 5 < y := (mul_lt_mul_iff_right₀ hr).mp (by linarith)
  have yhi : y < 1 / 3 := (mul_lt_mul_iff_right₀ hr).mp (by linarith)
  have yz : y < z := by
    apply (mul_lt_mul_iff_right₀ hr).mp
    have hp := mul_pos (sub_pos.mpr top) (sub_pos.mpr ylow)
    linarith
  have zhi : z < 1 := (mul_lt_mul_iff_right₀ hr).mp (by linarith)
  have scaled :
      8 * r^2 * (z - r * y - r) =
         (1 - r - r^2 - 8 * r^3) - 16 * e + 8 * (r * e) + 16 * (r^2 * e) := by
    calc
      _ = 8 * (r * (r * z) - r^2 * (r * y) - r^3) := by ring
      _ = 8 * (r * y - r * (r * y) - r * e - r^2 * (r * y) - r^3) := by rw [hz]; ring
      _ = _ := by rw [hy, hx]; ring
  have hpos : 0 < 8 * r^2 * (z - r * y - r) := by
    rw [scaled]
    linarith [mul_pos hr ep, mul_pos hr2 ep]
  have final : 0 < z - r * y - r :=
    (mul_pos_iff_of_pos_left (show 0 < 8 * r^2 by linarith)).mp hpos
  exact ⟨x, y, z, by linarith, by linarith, by linarith, yz, zhi,
    by linarith, by linarith, by linarith⟩

theorem concrete_bipartite_scales :
    ∃ x y z, x < 1 / 8 ∧ TwoSteps (3869 / 10000) 0 x y z :=
  bipartite_scales le_rfl (by norm_num)

end CliqueTest
