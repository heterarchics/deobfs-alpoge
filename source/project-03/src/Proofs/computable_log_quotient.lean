module
public import Proofs.schmidt_roth_bound
public import Proofs.computable_height_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem nat_log2_succ_recurrence_diophantine_approximation_bounds_3_3 (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem nat_log2_primrec_diophantine_approximation_bounds_3_3 : Primrec (Nat.log 2) := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (house_pow_le_pow_house.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nat_log2_succ_recurrence_diophantine_approximation_bounds_3_3, ← ih]

theorem computable_sub_diophantine_approximation_bounds_3 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_quotient_round {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => aux_final (n a) (d a) (t a) := by
  have he : Computable fun a => aux_32ndt (n a) (d a) (t a) :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 32) hn) (computable_pow_bounded_height_framework hd (computable_const_bound_expression_positivity 2))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))
  have hK : Computable fun a => aux_d1n2 (n a) (d a) (t a) :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_sub_diophantine_approximation_bounds_3 hd (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 2))) (computable_add_bounded_height_framework he (computable_const_bound_expression_positivity 1))
  have hE : Computable fun a => bound_r_m_N (2 * (n a - 1)) (aux_32ndt (n a) (d a) (t a)) :=
    computable_pow_bounded_height_framework (computable_add_bounded_height_framework he (computable_const_bound_expression_positivity 1)) (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_sub_diophantine_approximation_bounds_3 hn (computable_const_bound_expression_positivity 1))))
  have hh : Computable fun a => aux_combined (n a) (d a) (t a) :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework hE hK) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hn)
  exact computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 6) hh) he) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 2)))

theorem computable_bound_quotient {α : Type} [Primcodable α] {B : ℕ → ℕ} (tower_height_base : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => aux_composed_bound B (n a) (d a) (t a) := by
  have hk := computable_quotient_round hn hd ht
  have hB : Computable fun a => B (aux_final (n a) (d a) (t a)) := tower_height_base.comp hk
  have hL : Computable fun a =>
      aux_j0qk (B (aux_final (n a) (d a) (t a))) (B (aux_final (n a) (d a) (t a))) (aux_final (n a) (d a) (t a)) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hB hB) (computable_const_bound_expression_positivity 1)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hk (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))
  exact computable_mul_bounded_height_framework (computable_add_bounded_height_framework hL (computable_const_bound_expression_positivity 1)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 2))

theorem computability_of_composite_bounds_main : computability_of_composite_bounds := by
  intro B tower_height_base
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_bound_quotient tower_height_base h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => aux_param_d_t a.1 a.2 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 12) (computable_add_bounded_height_framework (nat_log2_primrec_diophantine_approximation_bounds_3_3.to_comp.comp hd) (computable_const_bound_expression_positivity 1)))
      (computable_pow_bounded_height_framework (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (computable_const_bound_expression_positivity 2)
  have hT : Computable fun a : ℕ × ℕ => aux_param_t a.2 := computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 12) ht) (computable_const_bound_expression_positivity 11)
  exact computable_mul_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 4)) (computable_add_bounded_height_framework (computable_bound_quotient tower_height_base hN hd hT)
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 2))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))))

end bounded_height_framework.diophantine_approximation_bounds_2
