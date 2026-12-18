import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Hanna

/- Store u n = a n / n at positive indices. In each convolution term
   the factor k+1 in a (k+1) then cancels its denominator. -/
private def nextTerm (m : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 2 then 1 else
    m * ((n - 1) * f (n - 1)) +
    ∑ k ∈ Finset.Icc 1 (n - 2),
      (m * (k + 1)^2 - 1) * f (k + 1) * ((n - k - 1) * f (n - k - 1))

private theorem nextTerm_congr (m : ℕ) {f g : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, f i = g i) : nextTerm m f n = nextTerm m g n := by
  unfold nextTerm
  split
  · rfl
  rw [h (n - 1) (by omega)]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  rw [h (k+1) (by omega), h (n-k-1) (by omega)]

private noncomputable def u (m n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n
    (fun t prev => nextTerm m (fun i => if hi : i < t then prev i hi else 0) t)

private theorem u_step (m n : ℕ) : u m n = nextTerm m (u m) n := by
  rw [u, Nat.strongRecOn_eq]
  apply nextTerm_congr
  intro i hi
  simp only [dite_eq_left hi]
  rfl

noncomputable def a (m n : ℕ) : ℤ := if n = 0 then 1 else ↑(n * u m n)

noncomputable def b (m n : ℕ) : ℝ :=
  (a m n : ℝ) / ((m : ℝ)^(n-1) * (Nat.factorial n : ℝ) ^ 2)

theorem a_zero (m : ℕ) : a m 0 = 1 := by simp [a]

theorem a_one (m : ℕ) : a m 1 = 1 := by
  rw [a, u_step m 1]
  norm_num [nextTerm]

private theorem a_posIndex (m n : ℕ) (hn : 0 < n) : a m n = ↑(n * u m n) :=
  ite_eq_right (by omega)

theorem a_rec (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (a m n : ℚ) = (m : ℚ) * (n : ℚ) *
      ((a m (n - 1) : ℚ) + ∑ k ∈ Finset.Icc 1 (n - 2),
        (((m : ℚ) * ((k : ℚ) + 1)^2 - 1) / ((m : ℚ) * ((k : ℚ) + 1))) *
          (a m (k + 1) : ℚ) * (a m (n - k - 1) : ℚ)) := by
  rw [a_posIndex _ _ (by omega : 0 < n), u_step m n, nextTerm,
    ite_eq_right (by omega : ¬ n < 2), a_posIndex _ _ (by omega : 0 < n-1)]
  push_cast
  rw [mul_comm (m : ℚ) (n : ℚ), mul_assoc, mul_add (m : ℚ), Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  have hc : 1 ≤ m * (k + 1)^2 := by
    change 0 < m * (k + 1)^2
    positivity
  rw [a_posIndex _ _ (by omega : 0 < k+1), a_posIndex _ _ (by omega : 0 < n-k-1),
    Nat.cast_sub hc]
  push_cast
  have hpos : (0 : ℚ) < m := by positivity
  field_simp

theorem b_nonneg (m n : ℕ) : 0 ≤ b m n := by
  have h : 0 ≤ a m n := by unfold a; split <;> positivity
  unfold b
  positivity

theorem b_two (m : ℕ) (hm : 1 ≤ m) : b m 2 = 1/2 := by
  have h : a m 2 = 2 * (m : ℤ) := by
    rw [a_posIndex _ _ (by decide : 0 < 2), u_step m 2, nextTerm]
    norm_num [u_step m 1, nextTerm]
  norm_num [b, h, Nat.factorial]
  have hpos : (0 : ℝ) < m := by positivity
  field_simp
  ring

/- Exact certificates for the two scales used below. -/
private def sample (m n : ℕ) : ℕ :=
  let row : List ℕ := if m = 2 then
    [1,
    1,
    2,
    22,
    562,
    24338,
    1561786,
    138092750,
    16066418306,
    2380235033794,
    437826500027666,
    97971145815056710,
    26220169288341721682,
    8273261255363262652466,
    3040051603524601412819114,
    1287151387594251806444219806,
    622149022286763237686754195458,
    340513323027133503431268644791682,
    209514090868794137025273855623201314,
    143991665805309432155304840741727837942,
    109900831138466387280548923939402140381938,
    92671331612900868135678341824111988600277970,
    85925936130920562154820204732423092044755455258,
    87231863297236711939700474550682118954451993298286,
    96581941876413067293292516311438541789503764413208962,
    116205076511505234657248879971939005533259642974035183938,
    151434578235755000394670955027484551388815742444837713908274,
    213092405182825772695601775466488683830404357304303935658609702,
    322867069656491249648660061096173823416554067091808614615954672914,
    525351075275201438606080984006840900051887459410645064965301487647986,
    915759008855484603591108026882108283054836859605471030846624148385784074]
  else
    [1,
    1,
    5,
    145,
    9505,
    1046120,
    169768030,
    37844820995,
    11077705577105,
    4122981722419120,
    1903281474674452130,
    1068027215987597565970,
    716411260226023757611130,
    566324538383676317831910020,
    521184944331724568623033095380,
    552526476734161907859821011561495,
    668563294066375837418074440622101905,
    915873001767249959207637889339723166120,
    1410289601493336881708219591832554310294730,
    2425364024863203273628393093353873765510643870,
    4631731039275428904273231376552516098876542153630,
    9771359021822126500808803666614483133349241648862720,
    22665770228712341222903180211266583755948451580114025380,
    57561424600759129429450961578475563202778651126682982474270,
    159418758490730767584435494385836928243578591893553940375963130,
    479772624543431136230891683035444628982575012232395453653972693120,
    1563811660752535881317843201980421063156314348684402774401771554405780,
    5503773899205142194693073488915867752247554086352667798194534540397995620,
    20856215252632705316726513188730128592990053385760625459397985737437536132980,
    84872679514403837344916336992742904498704488589663228722226132719674484240608620,
    369994029621715188311017368355933698749890895523755186787261471104352673107765138880]
  row[n]?.getD 0

private def RowCheck (m : ℕ) (i : Fin 31) : Prop :=
  sample m i = nextTerm m (sample m) i ∧
    (2 ≤ i.val → i.val * sample m i ≤ m^(i.val-1) * i.val.factorial ^ 2)

private instance (m : ℕ) (i : Fin 31) : Decidable (RowCheck m i) := by
  unfold RowCheck
  infer_instance

private theorem sample_check (m : ℕ) (hm : m = 2 ∨ m = 5) :
    ∀ i : Fin 31, RowCheck m i := by
  rcases hm with rfl | rfl <;> decide +kernel

private theorem sample_exact (m n : ℕ) (hm : m = 2 ∨ m = 5) (hn : n ≤ 30) :
    u m n = sample m n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [u_step]
    exact (nextTerm_congr m (fun i hi => ih i hi (by omega))).trans
      (sample_check m hm ⟨n, by omega⟩).1.symm

theorem b_small (m n : ℕ) (hm : m = 2 ∨ m = 5) (hn : 2 ≤ n) (hlt : n ≤ 30) :
    b m n ≤ 1 := by
  have hnat : n * sample m n ≤ m^(n-1) * n.factorial ^ 2 :=
    (sample_check m hm ⟨n, by omega⟩).2 hn
  have hmpos : 0 < m := by omega
  rw [b, a_posIndex _ _ (by omega : 0 < n), sample_exact m n hm hlt]
  push_cast
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hnat

private noncomputable def term (m n j : ℕ) : ℝ :=
  (n : ℝ) * ((j : ℝ) - 1 / ((m : ℝ) * j)) * b m j * b m (n-j) / (n.choose j : ℝ)^2

private theorem a_real (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (a m n : ℝ) = (m : ℝ) * (n : ℝ) *
      ((a m (n - 1) : ℝ) + ∑ k ∈ Finset.Icc 1 (n - 2),
        (((m : ℝ) * ((k : ℝ) + 1)^2 - 1) / ((m : ℝ) * ((k : ℝ) + 1))) *
          (a m (k + 1) : ℝ) * (a m (n - k - 1) : ℝ)) := by
  have h := congrArg (fun t : ℚ => (t : ℝ)) (a_rec m n hm hn)
  simp only [sq] at h ⊢
  push_cast at h
  exact h

private theorem term_eq (m n j : ℕ) (hm : 1 ≤ m) (hj : 0 < j) (hjn : j < n) :
    term m n j =
      (m : ℝ) * (n : ℝ) * (((j : ℝ) - 1 / ((m : ℝ) * j)) *
        (a m j : ℝ) * (a m (n-j) : ℝ)) /
        ((m : ℝ)^(n-1) * (n.factorial : ℝ)^2) := by
  have hfac : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn.le
  have hpow : (m : ℝ)^(n-1) = (m : ℝ)^(j-1) * m^(n-j-1) * m := by
    rw [show n-1 = j-1 + (n-j-1) + 1 by omega, pow_succ, pow_add]
  have hmpos : (0 : ℝ) < m := by positivity
  unfold term b
  rw [← hfac, hpow, mul_pow, mul_pow]
  have cancel (x y z r : ℝ) : (m : ℝ) * x * y / (z * m * r) = x * y / (z * r) := by
    rw [mul_assoc, mul_comm z, mul_assoc (m : ℝ) z, mul_div_mul_left _ _ hmpos.ne']
  rw [cancel]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem b_raw (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    b m n = b m (n - 1) / n + ∑ j ∈ Finset.Icc 2 (n - 1), term m n j := by
  conv_lhs =>
    rw [b, a_real m n hm (by omega), mul_add, add_div, Finset.mul_sum]
    rhs
    rw [div_eq_mul_inv, Finset.sum_mul]
  congr 1
  · have hfac : n.factorial = n * (n - 1).factorial := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n-1)
    have hpow : (m : ℝ)^(n-1) = (m : ℝ)^(n-1-1) * m := by
      exact (congrArg (fun k => (m : ℝ)^k)
        (show n-1 = n-1-1+1 by omega)).trans (pow_succ _ _)
    rw [hfac, Nat.cast_mul, b, hpow]
    have hpos : (0 : ℝ) < n := by positivity
    have hmpos : (0 : ℝ) < m := by positivity
    field_simp
  · refine Finset.sum_bij' (fun k _ => k+1) (fun j _ => j-1)
      (by intro k hk; simp only [Finset.mem_Icc] at *; omega)
      (by intro j hj; simp only [Finset.mem_Icc] at *; omega)
      (by intro k _; omega) (by intro j hj; simp only [Finset.mem_Icc] at *; omega) ?_
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hc : ((m : ℝ) * ((k : ℝ)+1)^2 - 1) / (m * (k + 1)) =
        ((k : ℝ) + 1) - 1 / (m * (k + 1)) := by
      have hmpos : (0 : ℝ) < m := by positivity
      field_simp
    rw [← div_eq_mul_inv, term_eq _ _ _ hm (by omega) (by omega), Nat.cast_add,
      Nat.cast_one, hc, show n - (k+1) = n-k-1 by omega]

theorem b_recur (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    b m n = (1 - 1 / ((m : ℝ) * n * (n - 1))) * b m (n - 1) +
      ∑ j ∈ Finset.Icc 2 (n - 2),
        (n : ℝ) * ((j : ℝ) - 1 / ((m : ℝ) * j)) * b m j * b m (n-j) /
          (n.choose j : ℝ)^2 := by
  have hsplit : (∑ j ∈ Finset.Icc 2 (n-1), term m n j) =
      (∑ j ∈ Finset.Icc 2 (n-2), term m n j) + term m n (n-1) := by
    simpa only [show n-2+1 = n-1 by omega] using
      Finset.sum_Icc_succ_top (by omega : 2 ≤ n-2+1) (term m n)
  have hchoose : n.choose (n-1) = n := by
    rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
  have hb : b m 1 = 1 := by norm_num [b, a_one]
  rw [b_raw m n hm hn, hsplit, add_comm (∑ j ∈ Finset.Icc 2 (n-2), term m n j),
    ← add_assoc]
  apply congrArg (fun t => t + ∑ j ∈ Finset.Icc 2 (n-2), term m n j)
  rw [term, hchoose, show n - (n-1) = 1 by omega, hb,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpos : (0 : ℝ) < n := by positivity
  have hmpos : (0 : ℝ) < m := by positivity
  have hsub : (0 : ℝ) < (n : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  field_simp
  ring

end Hanna
