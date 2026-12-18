import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Hanna

open PowerSeries

private theorem series_ivp {F G P : PowerSeries ℚ}
    (h₀ : constantCoeff F = constantCoeff G)
    (hf : derivative F = P * F) (hg : derivative G = P * G) : F = G := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h₀
    | succ n =>
      apply mul_right_cancel₀ (show (n : ℚ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      rw [← coeff_derivative, ← coeff_derivative, hf, hg, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      rw [ih p.2 (by omega)]

private theorem series_exp_iff (F E : PowerSeries ℚ) (he : constantCoeff E = 0) :
    F = (exp ℚ).subst E ↔ constantCoeff F = 1 ∧ derivative F = derivative E * F := by
  have hc : constantCoeff ((exp ℚ).subst E) = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero (a := E) he (exp ℚ)
    rw [constantCoeff_exp, map_one] at h
    exact h
  have hd : derivative ((exp ℚ).subst E) = derivative E * (exp ℚ).subst E := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero he), derivative_exp, mul_comm]
  constructor
  · rintro rfl
    exact ⟨hc, hd⟩
  · rintro ⟨h₀, hf⟩
    exact series_ivp (h₀.trans hc.symm) hf hd

private noncomputable def generating (a : ℕ → ℤ) : PowerSeries ℚ :=
  mk (fun n => (a n : ℚ))

private noncomputable def exponent (m : ℕ) (a : ℕ → ℤ) : PowerSeries ℚ :=
  mk (fun n => if n = 0 then 0 else if n = 1 then 1
    else ((m : ℚ) * (n : ℚ) ^ 2 - 1) * (a n : ℚ) / (m * (n : ℚ) ^ 2))

private theorem coeff_exponent_zero (m : ℕ) (a : ℕ → ℤ) :
    coeff 0 (derivative (exponent m a)) = 1 := by
  simp [coeff_derivative, exponent]

private theorem coeff_exponent_pos (m : ℕ) (a : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) :
    coeff k (derivative (exponent m a)) =
      ((m : ℚ) * ((k : ℚ) + 1) ^ 2 - 1) / (m * ((k : ℚ) + 1)) * (a (k + 1) : ℚ) := by
  rw [coeff_derivative, exponent, coeff_mk, ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.cast_add_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, pow_two, ← mul_assoc (m : ℚ),
    mul_div_mul_right _ _ (show (k : ℚ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)]

private theorem series_split (m n : ℕ) (a : ℕ → ℤ) (hn : 2 ≤ n) (ha : a 0 = 1) :
    coeff (n - 1) (derivative (exponent m a) * generating a) =
      ((a (n - 1) : ℚ) + ∑ k ∈ Finset.Icc 1 (n - 2),
        ((m : ℚ) * ((k : ℚ) + 1) ^ 2 - 1) / (m * ((k : ℚ) + 1)) *
          (a (k + 1) : ℚ) * (a (n - k - 1) : ℚ)) +
      ((m : ℚ) * (n : ℚ) ^ 2 - 1) / (m * (n : ℚ)) * (a n : ℚ) := by
  have hs : Finset.range (n - 1).succ = insert (n - 1) (insert 0 (Finset.Icc 1 (n - 2))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (derivative (exponent m a)) * coeff j (generating a)), hs,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp)]
  rw [coeff_exponent_pos m a _ (by omega), coeff_exponent_zero, one_mul,
    Nat.sub_self, Nat.sub_zero, generating, coeff_mk, ha, Int.cast_one, mul_one, coeff_mk,
    show n - 1 + 1 = n by omega, ← Nat.cast_add_one, show n - 1 + 1 = n by omega,
    add_comm]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_exponent_pos m a k (Finset.mem_Icc.mp hk).1, coeff_mk,
    show n - 1 - k = n - k - 1 by omega]

private theorem isolate_coeff (m n x y : ℚ) (hm : m ≠ 0) (hn : n ≠ 0) :
    x * n = y + (m * n ^ 2 - 1) / (m * n) * x ↔ x = m * n * y := by
  field_simp
  constructor <;> intro h <;> linarith

private theorem series_step (m n : ℕ) (a : ℕ → ℤ) (hm : 1 ≤ m) (hn : 2 ≤ n) (ha : a 0 = 1) :
    coeff (n - 1) (derivative (generating a)) =
      coeff (n - 1) (derivative (exponent m a) * generating a) ↔
    (a n : ℚ) = (m : ℚ) * (n : ℚ) * ((a (n - 1) : ℚ) +
      ∑ k ∈ Finset.Icc 1 (n - 2),
        ((m : ℚ) * ((k : ℚ) + 1) ^ 2 - 1) / (m * ((k : ℚ) + 1)) *
        (a (k + 1) : ℚ) * (a (n - k - 1) : ℚ)) := by
  rw [series_split m n a hn ha, coeff_derivative, generating, coeff_mk,
    ← Nat.cast_add_one, show n - 1 + 1 = n by omega]
  exact isolate_coeff _ _ _ _ (by exact_mod_cast (show m ≠ 0 by omega))
    (by exact_mod_cast (show n ≠ 0 by omega))

private theorem series_first (m : ℕ) (a : ℕ → ℤ) (ha : a 0 = 1) :
    coeff 0 (derivative (generating a)) =
      coeff 0 (derivative (exponent m a) * generating a) ↔ a 1 = 1 := by
  rw [coeff_derivative, coeff_mul]
  simp [coeff_exponent_zero, generating, ha]

theorem series_iff (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℤ) :
    (mk (fun n => (a n : ℚ)) = (exp ℚ).subst (mk (fun n =>
      if n = 0 then (0 : ℚ) else if n = 1 then 1
      else ((m : ℚ) * (n : ℚ) ^ 2 - 1) * (a n : ℚ) / (m * (n : ℚ) ^ 2)))) ↔
    a 0 = 1 ∧ a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (m : ℚ) * (n : ℚ) * ((a (n - 1) : ℚ) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          ((m : ℚ) * ((k : ℚ) + 1) ^ 2 - 1) / (m * ((k : ℚ) + 1)) *
          (a (k + 1) : ℚ) * (a (n - k - 1) : ℚ)) := by
  change generating a = (exp ℚ).subst (exponent m a) ↔ _
  rw [series_exp_iff _ _ (by simp [exponent])]
  have h₀ : constantCoeff (generating a) = 1 ↔ a 0 = 1 := by simp [generating]
  rw [h₀]
  constructor
  · rintro ⟨ha, hd⟩
    refine ⟨ha, (series_first m a ha).mp (congrArg (coeff 0) hd), fun n hn => ?_⟩
    exact (series_step m n a hm hn ha).mp (congrArg (coeff (n - 1)) hd)
  · rintro ⟨ha, h₁, hrec⟩
    refine ⟨ha, PowerSeries.ext fun k => ?_⟩
    by_cases hk : k = 0
    · subst k
      exact (series_first m a ha).mpr h₁
    · exact (series_step m (k + 1) a hm (by omega) ha).mpr (hrec _ (by omega))

theorem series_unique (m : ℕ) (hm : 1 ≤ m) (a b : ℕ → ℤ)
    (ha : mk (fun n => (a n : ℚ)) = (exp ℚ).subst (mk (fun n =>
      if n = 0 then (0 : ℚ) else if n = 1 then 1
      else ((m : ℚ) * (n : ℚ) ^ 2 - 1) * (a n : ℚ) / (m * (n : ℚ) ^ 2))))
    (hb : mk (fun n => (b n : ℚ)) = (exp ℚ).subst (mk (fun n =>
      if n = 0 then (0 : ℚ) else if n = 1 then 1
      else ((m : ℚ) * (n : ℚ) ^ 2 - 1) * (b n : ℚ) / (m * (n : ℚ) ^ 2)))) : a = b := by
  obtain ⟨ha₀, ha₁, ra⟩ := (series_iff m hm a).mp ha
  obtain ⟨hb₀, hb₁, rb⟩ := (series_iff m hm b).mp hb
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₀ : n = 0
    · subst n
      exact ha₀.trans hb₀.symm
    by_cases h₁ : n = 1
    · subst n
      exact ha₁.trans hb₁.symm
    have hn : 2 ≤ n := by omega
    apply Int.cast_injective (α := ℚ)
    rw [ra n hn, rb n hn, ih (n - 1) (by omega)]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    rw [ih (k + 1) (by omega), ih (n - k - 1) (by omega)]

end Hanna
