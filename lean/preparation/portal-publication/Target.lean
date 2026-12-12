import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (a : ℕ → ℤ) (L : ℝ),
    (PowerSeries.mk (fun n => (a n : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk (fun n =>
          if n = 0 then (0 : ℚ)
          else if n = 1 then 1
          else (2 * (n : ℚ) ^ 2 - 1) * (a n : ℚ) / (2 * (n : ℚ) ^ 2)))) ∧
    L ≠ 0 ∧
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2))
      Filter.atTop (nhds L)
