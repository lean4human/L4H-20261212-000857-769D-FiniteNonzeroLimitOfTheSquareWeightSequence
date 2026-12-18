import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HannaScaledBound

private theorem choose_three_le {n j : ℕ} (hj : 3 ≤ j) (hj' : j ≤ n - 3) :
    n.choose 3 ≤ n.choose j := by
  have half : ∀ k : ℕ, 3 ≤ k → k ≤ n / 2 → n.choose 3 ≤ n.choose k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      intro h
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ n / 2
  · exact half j hj h
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact half (n - j) (by omega) (by omega)

private theorem cast_choose_three (n : ℕ) (hn : 2 ≤ n) :
    (n.choose 3 : ℝ) = n * ((n : ℝ) - 1) * (n - 2) / 6 := by
  have h : (n.choose 3 : ℝ) * 3 = (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n.choose 3 * 3 = n.choose 2 * (n - 2) from
      Nat.choose_succ_right_eq n 2)
  rw [Nat.cast_sub hn, Nat.cast_ofNat, Nat.cast_choose_two] at h
  linarith

variable (m : ℕ)

private theorem numerator_bound {n j : ℕ} {x y d : ℝ} (hj : j ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x * y ≤ d) :
    (n : ℝ) * ((j : ℝ) - 1 / ((m : ℝ) * j)) * x * y ≤ (n : ℝ) ^ 2 * d := by
  have hj' : (j : ℝ) - 1 / ((m : ℝ) * j) ≤ n :=
    (sub_le_self _ (by positivity)).trans (by exact_mod_cast hj)
  rw [mul_assoc _ x y, sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj' (by positivity)) hd
    (mul_nonneg hx hy) (by positivity)

private theorem endpoint_bound {n j : ℕ} {x y : ℝ} (hn : 31 ≤ n) (hj : j ≤ n)
    (he : n.choose j = n.choose 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x * y ≤ 3 / 4) :
    (n : ℝ) * ((j : ℝ) - 1 / ((m : ℝ) * j)) * x * y / (n.choose j : ℝ) ^ 2 ≤
      3 / ((n : ℝ) - 1) ^ 2 := by
  have hn' : (31 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hsub : 0 < (n : ℝ) - 1 := by linarith
  refine (div_le_div_of_nonneg_right (numerator_bound m hj hx hy hd) (sq_nonneg _)).trans ?_
  rw [he, Nat.cast_choose_two]
  apply le_of_eq
  field_simp
  norm_num

private theorem interior_bound {n j : ℕ} {x y : ℝ} (hn : 31 ≤ n)
    (hj : 3 ≤ j) (hj' : j ≤ n - 3) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : x * y ≤ 9 / 4) :
    (n : ℝ) * ((j : ℝ) - 1 / ((m : ℝ) * j)) * x * y / (n.choose j : ℝ) ^ 2 ≤
      81 / (((n : ℝ) - 1) ^ 2 * (n - 2) ^ 2) := by
  have hn' : (31 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hsub : 0 < (n : ℝ) - 1 := by linarith
  have hsub' : 0 < (n : ℝ) - 2 := by linarith
  have hthree : (0 : ℝ) < n.choose 3 := by
    exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  have hsq : (n.choose 3 : ℝ) ^ 2 ≤ (n.choose j : ℝ) ^ 2 :=
    pow_le_pow_left₀ hthree.le (by exact_mod_cast choose_three_le hj hj') 2
  refine (div_le_div_of_nonneg_right (numerator_bound m (show j ≤ n by omega) hx hy hd)
    (sq_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans ?_
  rw [cast_choose_three n (by omega)]
  apply le_of_eq
  field_simp
  ring

private theorem total_bound {t : ℝ} (ht : 31 ≤ t) :
    3 / (t - 1) ^ 2 + (3 / (t - 1) ^ 2 +
      (t - 5) * (81 / ((t - 1) ^ 2 * (t - 2) ^ 2))) ≤ 10 / (t * (t - 1)) := by
  have hpos : 0 < t := by linarith
  have h1 : 0 < t - 1 := by linarith
  have h2 : 0 < t - 2 := by linarith
  have hmid : (t - 5) * (81 / ((t - 1) ^ 2 * (t - 2) ^ 2)) ≤ 3 / (t - 1) ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (t - 31)]
  calc
    _ ≤ 9 / (t - 1) ^ 2 := by
      refine (add_le_add le_rfl (add_le_add le_rfl hmid)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by field_simp; linarith

private theorem sum_bound (f : ℕ → ℝ) (n : ℕ) (hn : 31 ≤ n)
    (hl : f 2 ≤ 3 / ((n : ℝ) - 1) ^ 2)
    (hr : f (n - 2) ≤ 3 / ((n : ℝ) - 1) ^ 2)
    (hm : ∀ j, 3 ≤ j → j ≤ n - 3 →
      f j ≤ 81 / (((n : ℝ) - 1) ^ 2 * (n - 2) ^ 2)) :
    (∑ j ∈ Finset.Icc 2 (n - 2), f j) ≤ 10 / ((n : ℝ) * (n - 1)) := by
  have hs : Finset.Icc 2 (n - 2) = insert 2 (insert (n - 2) (Finset.Icc 3 (n - 3))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  refine le_trans (add_le_add hl (add_le_add hr ?_))
    (total_bound (t := n) (by exact_mod_cast hn))
  refine le_trans (Finset.sum_le_sum (fun j hj =>
    hm j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show n - 3 + 1 - 3 = n - 5 by omega,
    Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_ofNat]

/-- The two outer terms have a factor of one half. In the interior the
    binomial coefficient is at least `n.choose 3`. -/
theorem rem_upper (b : ℕ → ℝ) (n : ℕ) (hn : 31 ≤ n)
    (hb : ∀ j, 2 ≤ j → j < n → 0 ≤ b j ∧ b j ≤ 3 / 2) (h2 : b 2 = 1 / 2) :
    (∑ j ∈ Finset.Icc 2 (n - 2),
      (n : ℝ) * ((j : ℝ) - 1 / ((m : ℝ) * j)) * b j * b (n - j) / (n.choose j : ℝ) ^ 2) ≤
      10 / ((n : ℝ) * (n - 1)) := by
  have hb2 := hb 2 le_rfl (by omega)
  have hbn := hb (n - 2) (by omega) (by omega)
  refine sum_bound _ n hn ?_ ?_ ?_
  · apply endpoint_bound m hn (by omega) rfl hb2.1 hbn.1
    rw [h2]
    linarith [hbn.2]
  · rw [show n - (n - 2) = 2 by omega]
    apply endpoint_bound m hn (by omega) (Nat.choose_symm (by omega)) hbn.1 hb2.1
    rw [h2]
    linarith [hbn.2]
  · intro j hj hj'
    have hx := hb j (by omega) (by omega)
    have hy := hb (n - j) (by omega) (by omega)
    apply interior_bound m hn hj hj' hx.1 hy.1
    nlinarith [mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 3/2)]

end HannaScaledBound
