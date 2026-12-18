import Target
import HannaScaledFinal
import HannaSeries

open Hanna

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨L, hp, ht⟩ := scaled_result 2 (by decide)
  refine ⟨a 2, L, ?_, hp, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      (series_iff 2 (by decide) (a 2)).mpr ⟨a_zero 2, a_one 2, fun n hn => a_rec 2 n (by decide) hn⟩
  · simpa only [Nat.cast_ofNat] using ht
