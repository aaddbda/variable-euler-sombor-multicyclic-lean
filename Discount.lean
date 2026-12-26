module
public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt

/- Scalar checks for the positive-parameter minimum. No graph hypotheses
   are encoded in this file. Minimum.lean handles graph counts. -/
public section
namespace Discount
open Real

theorem rho_bounds (t : ℝ) (ht : 2 < t) :
    0 < 5 / 2 - √(6 + 1 / t ^ 2) ∧ 5 / 2 - √(6 + 1 / t ^ 2) < 1 / 16 := by
  have hs : 4 < t ^ 2 := by nlinarith
  have hi : 1 / t ^ 2 < 1 / (4:ℝ) := one_div_lt_one_div_of_lt (by norm_num) hs
  have hj : 0 < 1 / t ^ 2 := by positivity
  have hk := Real.sq_sqrt (show (0:ℝ) ≤ 6 + 1 / t ^ 2 by positivity)
  have hh := Real.sqrt_nonneg (6 + 1 / t ^ 2)
  constructor <;> nlinarith

private theorem sqrt_lower (u v d : ℝ) (hd : 4 ≤ d) (hv : 0 ≤ v)
    (h : u ^ 2 < 64 * d ^ 2 * v) : u < 8 * d * √v := by
  have hr : (8 * d * √v) ^ 2 = 64 * d ^ 2 * v := by
    rw [mul_pow, Real.sq_sqrt hv]; ring
  have hn : 0 ≤ 8 * d * √v := by positivity
  nlinarith only [h,hr,hn]

theorem large_degree (d : ℝ) (hd : 4 ≤ d) :
    d * max (d / 2 - √d) ((d + 2) / 2 - √(2 * d)) <
      (d - 2) * (d - 3) / 2 - (d - 3) / 8 := by
  have hx : 0 ≤ d - 4 := by linarith
  have p : (21 * d - 27) ^ 2 < 64 * d ^ 2 * d := by
    have id : 64 * d ^ 2 * d - (21 * d - 27) ^ 2 =
        64 * (d - 4) ^ 3 + 327 * (d - 4) ^ 2 + 678 * (d - 4) + 847 := by ring
    rw [← sub_pos, id]; positivity
  have q : (29 * d - 27) ^ 2 < 64 * d ^ 2 * (2 * d) := by
    have id : 64 * d ^ 2 * (2 * d) - (29 * d - 27) ^ 2 =
        128 * (d - 4) ^ 3 + 695 * (d - 4) ^ 2 + 982 * (d - 4) + 271 := by ring
    rw [← sub_pos, id]; positivity
  have a := sqrt_lower _ _ _ hd (by linarith : 0 ≤ d) p
  have b := sqrt_lower _ _ _ hd (by linarith : 0 ≤ 2 * d) q
  rcases le_total (d / 2 - √d) ((d + 2) / 2 - √(2 * d)) with h|h
  · rw [max_eq_right h]; linarith only [b]
  · rw [max_eq_left h]; linarith only [a]

theorem incidence_cap (s b a l m : ℝ)
    (ha : 0 ≤ a) (hl : 0 ≤ l) (h₃ : m ≤ 3 * (s + a)) (h₂ : m ≤ 2 * (b + l)) :
    m ≤ min (3 * s) (2 * b) + 3 * a + 2 * l := by
  rcases le_total (3 * s) (2 * b) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem strict_margin (rho a l m c D R : ℝ)
    (hr : 0 < rho) (hu : rho < 1 / 16) (ha : 0 ≤ a)
    (hne : 0 < a + l) (hm : m ≤ c + 3 * a + 2 * l)
    (hR : R ≤ a / 2 + m * rho + (D - a) - l / 8) : R < D + c * rho := by
  have h := mul_le_mul_of_nonneg_right hm hr.le
  have hh : 0 < 3 * a + 2 * l := by linarith
  have hp := mul_lt_mul_of_pos_left hu hh
  linarith

end Discount
