module
public import Proofs.computable_height_bound_4
public import Proofs.computable_nat_ops
public import Proofs.nat_log2_computable

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_height_and_lattice_definitions_2 (hN : Computable N) (ht : Computable t) : Computable fun a => growth_rate_bound_height_and_lattice_definitions (N a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 24) hN) (computable_add_bounded_height_framework hN (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))).of_eq fun _ => rfl

theorem computable_height_and_lattice_definitions_3 (hN : Computable N) (ht : Computable t) : Computable fun a => squared_growth_rate_bound (N a) (t a) :=
  (computable_pow_bounded_height_framework (computable_height_and_lattice_definitions_2 hN ht) (computable_const_bound_expression_positivity 2)).of_eq fun _ => rfl

theorem computable_height_and_lattice_definitions_4 (hN : Computable N) (hq : Computable q) : Computable fun a => log_bound_height_and_lattice_definitions (N a) (q a) :=
  (computable_add_bounded_height_framework (diophantine_approximation_bounds_2.nat_log2_computable.comp (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_add_bounded_height_framework hq (computable_const_bound_expression_positivity 1))) hN)) (computable_const_bound_expression_positivity 1)).of_eq
    fun _ => rfl

theorem computable_height_and_lattice_definitions_5 (hN : Computable N) (hq : Computable q) : Computable fun a => linear_bound_height_and_lattice_definitions (N a) (q a) :=
  have hb := computable_height_and_lattice_definitions_4 hN hq
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework hN (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hb (computable_const_bound_expression_positivity 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_binary_composition_height_and_lattice_definitions (hN : Computable N) (hq : Computable q) : Computable fun a => offset_bound_height_and_lattice_definitions (N a) (q a) :=
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_height_and_lattice_definitions_4 hN hq) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_height_and_lattice_definitions_5 hN hq))) (computable_const_bound_expression_positivity 4)).of_eq fun _ => rfl

theorem computable_ternary_composition_1 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => scaled_offset (N a) (q a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 16) hN) (computable_binary_composition_height_and_lattice_definitions hN hq)) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))).of_eq fun _ => rfl

theorem computable_ternary_composition_2 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => power_of_four_bound (N a) (q a) (t a) :=
  (computable_nat_sub_height_and_lattice_definitions (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 4) (computable_nat_div (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_const_bound_expression_positivity 3))
    (computable_height_and_lattice_definitions_4 hN hq)) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (computable_const_bound_expression_positivity 1)).of_eq fun _ => rfl

theorem computable_quaternary_composition_1 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => quadratic_form_height_and_lattice_definitions (N a) (q a) (d a) (t a) :=
  (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hd) (computable_pow_bounded_height_framework hN (computable_const_bound_expression_positivity 2)))
    (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_binary_composition_height_and_lattice_definitions hN hq))) (computable_const_bound_expression_positivity 1)).of_eq fun _ => rfl

theorem computable_quaternary_composition_2 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => cubic_expression (N a) (q a) (d a) (t a) :=
  have hm := computable_ternary_composition_2 hN hq ht
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hm) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework hm (computable_const_bound_expression_positivity 1)))
    (computable_add_bounded_height_framework (computable_height_and_lattice_definitions_3 hN ht) (computable_const_bound_expression_positivity 1))) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_quaternary_composition_1 hN hq hd ht))) (computable_const_bound_expression_positivity 5)).of_eq
    fun _ => rfl

theorem computable_quaternary_op_3 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => linear_in_d_bound (N a) (q a) (d a) (t a) :=
  (computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_ternary_composition_2 hN hq ht) (computable_const_bound_expression_positivity 1)) hN)
    (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_binary_composition_height_and_lattice_definitions hN hq))) (computable_const_bound_expression_positivity 1))).of_eq fun _ => rfl

theorem computable_quaternary_op_4 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => scaled_cubic (N a) (q a) (d a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hN (computable_add_bounded_height_framework (computable_ternary_composition_1 hN hq ht) (computable_binary_composition_height_and_lattice_definitions hN hq))) (computable_quaternary_composition_2 hN hq hd ht)).of_eq
    fun _ => rfl

theorem computable_ternary_op_3 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => triple_product_height_and_lattice_definitions (N a) (q a) (t a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_ternary_composition_1 hN hq ht) hN) (computable_height_and_lattice_definitions_3 hN ht)).of_eq fun _ => rfl

theorem computable_quaternary_op_5 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => auxiliary_degree_composition (N a) (q a) (d a) (t a) :=
  have hm := computable_ternary_composition_2 hN hq ht
  have hD := computable_quaternary_op_4 hN hq hd ht
  (computable_add_bounded_height_framework (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hD) (computable_const_bound_expression_positivity 2)) (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 4) hm)) (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hm (computable_const_bound_expression_positivity 1)) hD)).of_eq
    fun _ => rfl

theorem computable_quinary_op (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) : Computable fun a => recursive_step_base (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_quaternary_composition_2 hN hq hd ht
  have hA := computable_quaternary_composition_1 hN hq hd ht
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hd hN) (computable_add_bounded_height_framework hu (computable_const_bound_expression_positivity 1)))
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hT) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hA) (computable_quaternary_op_3 hN hq hd ht))
      (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hA))) hT) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_quaternary_op_5 hN hq hd ht)) hN))).of_eq fun _ => rfl

theorem computable_ternary_op_4 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => scaled_power_bound_height_and_lattice_definitions (N a) (q a) (t a) :=
  (computable_mul_bounded_height_framework hq (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_height_and_lattice_definitions_3 hN ht) (computable_const_bound_expression_positivity 1)) hN)).of_eq fun _ => rfl

theorem computable_quaternary_op_6 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t) :
    Computable fun a => composite_bound_expression_height_and_lattice_definitions_2 (N a) (q a) (d a) (t a) :=
  have hA := computable_quaternary_composition_1 hN hq hd ht
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hA) (computable_quaternary_op_3 hN hq hd ht)) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hA))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_ternary_op_3 hN hq ht) (computable_ternary_op_4 hN hq ht))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) hd) hN) (computable_const_bound_expression_positivity 8)))) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hN)) (computable_const_bound_expression_positivity 4)).of_eq fun _ => rfl

end Constants

theorem recursive_step_succ_unfold (N q d t u j : ℕ) : recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * auxiliary_degree_composition N q d t)
      (fun _ x => x + auxiliary_degree_composition N q d t + (d - 1) * (4 * (x + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show recursive_sequence_height_and_lattice_definitions N q d t u (j + 1 + 1) = recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t +
      (d - 1) * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computability_of_senary_op_with_index (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => recursive_sequence_height_and_lattice_definitions (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_quaternary_op_5 hN hq hd ht
  have hC := computable_quinary_op hN hq hd ht hu
  have reduce_polynomial_identity_to_S : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + auxiliary_degree_composition (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + auxiliary_degree_composition (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          recursive_step_base (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    computable_add_bounded_height_framework (computable_add_bounded_height_framework e2 (hK.comp f1)) (computable_mul_bounded_height_framework (computable_nat_sub_height_and_lattice_definitions (hd.comp f1) (computable_const_bound_expression_positivity 1))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) (computable_add_bounded_height_framework e2 (hK.comp f1))) (computable_const_bound_expression_positivity 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (computable_mul_bounded_height_framework (hd.comp Computable.fst) (hK.comp Computable.fst)) reduce_polynomial_identity_to_S.to₂
  refine (Computable.nat_casesOn hj (computable_const_bound_expression_positivity 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (recursive_step_succ_unfold (N a) (q a) (d a) (t a) (u a) n).symm

theorem computability_of_senary_op_with_index_2 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => recurrence_term (N a) (q a) (d a) (t a) (u a) (j a) :=
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) (computable_add_bounded_height_framework (computability_of_senary_op_with_index hN hq hd ht hu (computable_nat_sub_height_and_lattice_definitions hj (computable_const_bound_expression_positivity 1)))
    (computable_quaternary_op_5 hN hq hd ht))) (computable_const_bound_expression_positivity 2)) (computable_quinary_op hN hq hd ht hu)).of_eq fun _ => rfl

theorem computability_of_quinary_op_2 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht : Computable t)
    (hu : Computable u) : Computable fun a => large_bound_to_eighth (N a) (q a) (d a) (t a) (u a) :=
  (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework hN hq) hd) ht) hu) (computable_ternary_composition_2 hN hq ht)) (computable_height_and_lattice_definitions_3 hN ht))
    (computable_quaternary_composition_1 hN hq hd ht)) (computable_quaternary_composition_2 hN hq hd ht)) (computable_quaternary_op_3 hN hq hd ht))
    (computable_ternary_op_3 hN hq ht)) (computable_quaternary_op_4 hN hq hd ht)) (computable_quaternary_op_5 hN hq hd ht))
    (computable_quinary_op hN hq hd ht hu)) (computability_of_senary_op_with_index hN hq hd ht hu (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 1))))
    (computability_of_senary_op_with_index_2 hN hq hd ht hu (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 1)))) (computable_quaternary_op_6 hN hq hd ht))
    (computable_ternary_op_4 hN hq ht)) (computable_const_bound_expression_positivity 10)) (computable_const_bound_expression_positivity 8)).of_eq fun _ => rfl

end Degrees

theorem computability_preservation_prop_instance : computability_preservation_prop := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computability_of_quinary_op_2 hN hq hd ht hu
  exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (hB.comp (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 5) (computable_pow_bounded_height_framework hk (computable_const_bound_expression_positivity 2)))) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework hcF (computable_const_bound_expression_positivity 1)))
    (computable_add_bounded_height_framework hu (computable_const_bound_expression_positivity 1))) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 6) (computable_pow_bounded_height_framework hd (computable_const_bound_expression_positivity 2))) (computable_pow_bounded_height_framework hN (computable_const_bound_expression_positivity 2)))).of_eq fun _ => rfl

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
