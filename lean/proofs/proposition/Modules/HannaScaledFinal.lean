import HannaScaled
import HannaScaledLimit
import HannaScaledBound

open Filter

namespace Hanna

theorem scaled_lower (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (1 - 1 / ((n:ℝ)*(n-1))) * b m (n-1) ≤ b m n := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₁ : (0:ℝ) < n - 1 := by linarith
  rw [b_recur m n hm hn]
  apply le_add_of_le_of_nonneg
  · apply mul_le_mul_of_nonneg_right _ (b_nonneg _ _)
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn₀.le hm') hn₁.le
  apply Finset.sum_nonneg
  intro j hj
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hj₀ : (0:ℝ) < j := by linarith
  have h : 0 ≤ (j:ℝ) - 1 / ((m:ℝ) * j) := by
    rw [sub_nonneg]
    apply le_trans (one_div_le_one_div_of_le hj₀ (le_mul_of_one_le_left hj₀.le hm'))
    rw [div_le_iff₀ hj₀]
    nlinarith
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h)
    (b_nonneg _ _)) (b_nonneg _ _)) (sq_nonneg _)

theorem scaled_upper (m n : ℕ) (hm : 1 ≤ m) (hn : 31 ≤ n)
    (hb : ∀ j, 2 ≤ j → j < n → b m j ≤ 3/2) :
    b m n ≤ b m (n-1) + 10 / ((n:ℝ)*(n-1)) := by
  rw [b_recur m n hm (by omega)]
  apply add_le_add _ (HannaScaledBound.rem_upper m (b m) n hn
    (fun j hj hjn => ⟨b_nonneg m j, hb j hj hjn⟩) (b_two m hm))
  have h : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h₀ : 0 ≤ (n:ℝ) - 1 := sub_nonneg.mpr h
  apply mul_le_of_le_one_left (b_nonneg _ _)
  exact sub_le_self _ (by positivity)

theorem scaled_result (m : ℕ) (hm : m = 2 ∨ m = 5) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto
      (fun n : ℕ => (a m n : ℝ) / ((m : ℝ)^n * (n.factorial : ℝ)^2))
      atTop (nhds L) := by
  have hp : 1 ≤ m := by omega
  obtain ⟨L, hL, ht⟩ := ScaledLimit.convergence (b m) (b_two m hp)
    (fun n hn => scaled_lower m n hp hn) (fun n => b_small m n hm)
    (fun n hn => scaled_upper m n hp hn)
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hp
  have hL₀ : 0 < L := by linarith
  refine ⟨L / m, (div_pos hL₀ hm₀).ne', ?_⟩
  apply (ht.div_const (m:ℝ)).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have he : (m:ℝ)^n = (m:ℝ)^(n-1) * m := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  unfold b
  rw [he, div_div, mul_right_comm]

end Hanna
