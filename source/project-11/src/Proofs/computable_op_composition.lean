import Proofs.computable_height_bound
import Proofs.computable_nat_operations
import Proofs.nat_log2_computability
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_pair_map (hN : Computable N) (ht : Computable t) : Computable fun a => growth_rate_bound_height_and_lattice_definitions (N a) (t
    a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 24) hN) (computable_add_bounded_height_framework hN (computable_const_nat_bounded_height_framework 1))) (computable_add_bounded_height_framework ht (computable_const_nat_bounded_height_framework 1))).of_eq fun _ => rfl

theorem computable_op_t_two_args (hN : Computable N) (ht : Computable t) : Computable fun a => squared_growth_rate_bound (N
    a) (t a) :=
  (computable_pow_bounded_height_framework (computable_pair_map hN ht) (computable_const_nat_bounded_height_framework 2)).of_eq fun _ => rfl

theorem computable_op_q_two_args (hN : Computable N) (hq : Computable q) : Computable fun a => log_bound_height_and_lattice_definitions (N a) (q
    a) :=
  (computable_add_bounded_height_framework (liouville_witt_cardinality.nat_log2_computable.comp (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 8) (computable_add_bounded_height_framework hq (computable_const_nat_bounded_height_framework 1))) hN)) (computable_const_nat_bounded_height_framework
      1)).of_eq
    fun _ => rfl

theorem computable_two_arg_op_q2 (hN : Computable N) (hq : Computable q) : Computable fun a => linear_bound_height_and_lattice_definitions (N
    a) (q a) :=
  have hb := computable_op_q_two_args hN hq
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework hN (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hb (computable_const_nat_bounded_height_framework 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_two_arg_op_q3 (hN : Computable N) (hq : Computable q) : Computable fun a => offset_bound_height_and_lattice_definitions (N
    a) (q a) :=
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_op_q_two_args hN hq) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_two_arg_op_q2 hN hq))) (computable_const_nat_bounded_height_framework
      4)).of_eq fun _ => rfl

theorem computable_ternary_composition_1 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => scaled_offset (N a) (q a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 16) hN) (computable_two_arg_op_q3 hN hq)) (computable_add_bounded_height_framework ht (computable_const_nat_bounded_height_framework 1))).of_eq fun _ => rfl

theorem computable_ternary_composition_2 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => power_of_four_bound (N a) (q a) (t a) :=
  (computable_nat_sub_height_and_lattice_definitions (computable_pow_bounded_height_framework (computable_const_nat_bounded_height_framework 4) (computable_nat_div (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_const_nat_bounded_height_framework 3))
    (computable_op_q_two_args hN hq)) (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 2))) (computable_const_nat_bounded_height_framework 1)).of_eq fun _ => rfl

theorem computable_four_arg_op_q4 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => quadratic_form_height_and_lattice_definitions (N a) (q a) (d a) (t a) :=
  (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hd) (computable_pow_bounded_height_framework hN (computable_const_nat_bounded_height_framework 2)))
    (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_two_arg_op_q3 hN hq))) (computable_const_nat_bounded_height_framework 1)).of_eq fun _ => rfl

theorem computable_four_arg_op_q5 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => bound_expression_a (N a) (q a) (d a) (t a) :=
  have hm := computable_ternary_composition_2 hN hq ht
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) hm) (computable_const_nat_bounded_height_framework 4)) (computable_add_bounded_height_framework hm (computable_const_nat_bounded_height_framework 1)))
    (computable_add_bounded_height_framework (computable_op_t_two_args hN ht) (computable_const_nat_bounded_height_framework 1))) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 8) (computable_four_arg_op_q4 hN hq hd ht))) (computable_const_nat_bounded_height_framework
        5)).of_eq
    fun _ => rfl

theorem computable_four_arg_op_q6 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => linear_in_d_bound (N a) (q a) (d a) (t a) :=
  (computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_ternary_composition_2 hN hq ht) (computable_const_nat_bounded_height_framework 1)) hN)
    (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_two_arg_op_q3 hN hq))) (computable_const_nat_bounded_height_framework 1))).of_eq fun _ => rfl

theorem computable_four_arg_op_q7 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => scaled_cubic (N a) (q a) (d a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hN (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_two_arg_op_q3 hN hq))) (computable_four_arg_op_q5 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computable_ternary_op_3 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => triple_product_height_and_lattice_definitions (N a) (q a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_ternary_composition_1 hN hq ht) hN) (computable_op_t_two_args hN ht)).of_eq fun _ => rfl

theorem computable_four_arg_op_q8 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => bound_expression_b (N a) (q a) (d a) (t a) :=
  have hm := computable_ternary_composition_2 hN hq ht
  have hD := computable_four_arg_op_q7 hN hq hd ht
  (computable_add_bounded_height_framework (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hD (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hm)) (computable_const_nat_bounded_height_framework 4)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) hm) (computable_const_nat_bounded_height_framework 2)))
    (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hm (computable_const_nat_bounded_height_framework 1)) hD)).of_eq
    fun _ => rfl

theorem computable_five_arg_op_q9 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => bound_expression_c (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_four_arg_op_q5 hN hq hd ht
  have hA := computable_four_arg_op_q4 hN hq hd ht
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hd hN) (computable_add_bounded_height_framework hu (computable_const_nat_bounded_height_framework 1)))
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hT) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hA) (computable_four_arg_op_q6 hN hq hd
        ht))
      (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hA))) hT) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_four_arg_op_q8 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computable_ternary_op_4 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => scaled_power_bound_height_and_lattice_definitions (N a) (q a) (t a) :=
  (computable_mul_bounded_height_framework hq (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_op_t_two_args hN ht) (computable_const_nat_bounded_height_framework 1)) hN)).of_eq fun _ => rfl

theorem computable_four_arg_op_composition (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => bound_expression_d (N a) (q a) (d a) (t a) :=
  have hA := computable_four_arg_op_q4 hN hq hd ht
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) hA) (computable_four_arg_op_q6 hN hq hd ht)) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) hA))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_ternary_op_3 hN hq ht) (computable_ternary_op_4 hN hq ht))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 8) hd) hN) (computable_const_nat_bounded_height_framework 8)))) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) hN)) (computable_const_nat_bounded_height_framework
          4)).of_eq fun _ => rfl

end Constants

theorem recursive_sequence_succ_unfolding (N q d t u j : ℕ) : recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * bound_expression_b N q d t)
      (fun _ x => x + bound_expression_b N q d t + (d - 1) * (4 * (x + bound_expression_b N q d t) + 2 + bound_expression_c N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show recursive_sequence_height_and_lattice_definitions N q d t u (j + 1 + 1) = recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + bound_expression_b N q d t +
      (d - 1) * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + bound_expression_b N q d t) + 2 + bound_expression_c N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_six_arg_recursive_composition (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => recursive_sequence_height_and_lattice_definitions (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_four_arg_op_q8 hN hq hd ht
  have hC := computable_five_arg_op_q9 hN hq hd ht hu
  have reduce_polynomial_identity_to_S : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + bound_expression_b (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + bound_expression_b (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          bound_expression_c (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    computable_add_bounded_height_framework (computable_add_bounded_height_framework e2 (hK.comp f1)) (computable_mul_bounded_height_framework (computable_nat_sub_height_and_lattice_definitions (hd.comp f1) (computable_const_nat_bounded_height_framework 1))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) (computable_add_bounded_height_framework e2 (hK.comp f1))) (computable_const_nat_bounded_height_framework 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (computable_mul_bounded_height_framework (hd.comp Computable.fst) (hK.comp Computable.fst)) reduce_polynomial_identity_to_S.to₂
  refine (Computable.nat_casesOn hj (computable_const_nat_bounded_height_framework 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (recursive_sequence_succ_unfolding (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_seven_arg_recurrence_composition (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => recurrence_term (N a) (q a) (d a) (t a) (u a) (j a) :=
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) (computable_add_bounded_height_framework (computable_six_arg_recursive_composition hN hq hd ht hu (computable_nat_sub_height_and_lattice_definitions hj (computable_const_nat_bounded_height_framework 1)))
    (computable_four_arg_op_q8 hN hq hd ht))) (computable_const_nat_bounded_height_framework 2)) (computable_five_arg_op_q9 hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_five_arg_grand_bound_composition (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => grand_bound_to_the_eighth (N a) (q a) (d a) (t a) (u a) :=
  (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework
      (computable_add_bounded_height_framework
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework hN hq) hd) ht) hu) (computable_ternary_composition_2 hN hq ht)) (computable_op_t_two_args hN ht))
    (computable_four_arg_op_q4 hN hq hd ht)) (computable_four_arg_op_q5 hN hq hd ht)) (computable_four_arg_op_q6 hN hq hd ht))
    (computable_ternary_op_3 hN hq ht)) (computable_four_arg_op_q7 hN hq hd ht)) (computable_four_arg_op_q8 hN hq hd ht))
    (computable_five_arg_op_q9 hN hq hd ht hu)) (computable_six_arg_recursive_composition hN hq hd ht hu (computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 1))))
    (computable_seven_arg_recurrence_composition hN hq hd ht hu (computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 1)))) (computable_four_arg_op_composition hN hq hd ht))
    (computable_ternary_op_4 hN hq ht)) (computable_const_nat_bounded_height_framework 10)) (computable_const_nat_bounded_height_framework 8)).of_eq fun _ => rfl

end Degrees

theorem five_arg_computable_instance_inhabited : computable_five_argument_composition := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_five_arg_grand_bound_composition hN hq hd ht hu
  exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (hB.comp (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 5) (computable_pow_bounded_height_framework hk (computable_const_nat_bounded_height_framework 2)))) (computable_const_nat_bounded_height_framework 1)) (computable_add_bounded_height_framework hcF
      (computable_const_nat_bounded_height_framework 1)))
    (computable_add_bounded_height_framework hu (computable_const_nat_bounded_height_framework 1))) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 6) (computable_pow_bounded_height_framework hd (computable_const_nat_bounded_height_framework 2))) (computable_pow_bounded_height_framework hN (computable_const_nat_bounded_height_framework
        2)))).of_eq fun _ => rfl

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
