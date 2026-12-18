import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

namespace ScaledLimit

variable (v : ℕ → ℝ)

theorem lower (h₂ : v 2 = 1/2)
    (hl : ∀ n : ℕ, 3 ≤ n → (1 - 1 / ((n:ℝ) * (n-1))) * v (n-1) ≤ v n)
    (n : ℕ) (hn : 2 ≤ n) : 1/4 + 1/(2*(n:ℝ)) ≤ v n := by
  induction n, hn using Nat.le_induction with
  | base => rw [h₂]; norm_num
  | succ n hn ih =>
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (n:ℝ) := by linarith
    have hstep := hl (n+1) (by omega)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
    have hc : 0 ≤ 1 - 1 / (((n:ℝ)+1)*n) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    rw [Nat.cast_add, Nat.cast_one]
    apply le_trans _ ((mul_le_mul_of_nonneg_left ih hc).trans hstep)
    field_simp
    nlinarith

/-- The compensation turns the summable error into a monotonicity estimate. -/
noncomputable def adjusted (n : ℕ) : ℝ := v n + 10 / n

theorem adjusted_step (n : ℕ) (hn : 31 ≤ n)
    (h : v n ≤ v (n-1) + 10 / ((n:ℝ)*(n-1))) :
    adjusted v n ≤ adjusted v (n-1) := by
  have h₁ : (31:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ) - 1 := by linarith
  have h₃ : 0 < (n:ℝ) := by linarith
  unfold adjusted
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have he : 10 / ((n:ℝ)*(n-1)) + 10/n = 10/((n:ℝ)-1) := by
    field_simp
    ring
  linarith

theorem convergence
    (h₂ : v 2 = 1/2)
    (hl : ∀ n : ℕ, 3 ≤ n → (1 - 1 / ((n:ℝ)*(n-1))) * v (n-1) ≤ v n)
    (hs : ∀ n : ℕ, 2 ≤ n → n ≤ 30 → v n ≤ 1)
    (hu : ∀ n : ℕ, 31 ≤ n → (∀ j, 2 ≤ j → j < n → v j ≤ 3/2) →
        v n ≤ v (n-1) + 10 / ((n:ℝ)*(n-1))) :
    ∃ L : ℝ, 1/4 ≤ L ∧ Tendsto v atTop (nhds L) := by
  have hcap (n : ℕ) (hn : 30 ≤ n) : adjusted v n ≤ 3/2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 30
      · subst n
        unfold adjusted
        have := hs 30 (by decide) le_rfl
        norm_num
        linarith
      have hn' : 31 ≤ n := by omega
      apply le_trans _ (ih (n-1) (by omega) (by omega))
      apply adjusted_step _ n hn'
      apply hu n hn'
      intro j hj hjn
      by_cases hj' : j ≤ 30
      · linarith [hs j hj hj']
      have h := ih j hjn (by omega)
      unfold adjusted at h
      have : 0 ≤ (10:ℝ)/j := by positivity
      linarith
  have hbound (j : ℕ) (hj : 2 ≤ j) : v j ≤ 3/2 := by
    by_cases h : j ≤ 30
    · linarith [hs j hj h]
    have hc := hcap j (by omega)
    unfold adjusted at hc
    have : 0 ≤ (10:ℝ)/j := by positivity
    linarith
  let w := fun n : ℕ => adjusted v (n+30)
  have hm : Antitone w := by
    apply antitone_nat_of_succ_le
    intro n
    have hn : 31 ≤ n+1+30 := by omega
    have h := adjusted_step v _ hn (hu _ hn (fun j hj _ => hbound j hj))
    rw [show n+1+30-1 = n+30 by omega] at h
    exact h
  have hw (n : ℕ) : (1:ℝ)/4 ≤ w n := by
    apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ (10:ℝ)/(↑(n+30 : ℕ)) by positivity))
    exact le_trans (le_add_of_nonneg_right (by positivity)) (lower v h₂ hl (n+30) (by omega))
  have hbb : BddBelow (Set.range w) := by
    refine ⟨1/4, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hw i
  refine ⟨⨅ n, w n, le_ciInf hw, ?_⟩
  have ht : Tendsto (adjusted v) atTop (nhds (⨅ n, w n)) :=
    (tendsto_add_atTop_iff_nat 30).mp (tendsto_atTop_ciInf hm hbb)
  have hlim := ht.sub (tendsto_const_div_atTop_nhds_zero_nat (10:ℝ))
  simpa only [adjusted, add_sub_cancel_right, sub_zero] using hlim

end ScaledLimit
