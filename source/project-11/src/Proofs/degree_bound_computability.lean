import Proofs.composite_bound_function
import Proofs.computable_op_composition
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_composition_with_d (hd : Computable d) : Computable fun a => error_bound_coefficient (d a) :=
  (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 16) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 2))).of_eq fun _ => rfl

private theorem computable_pair_evaluation (hN : Computable N) (hd : Computable d) :
    Computable fun a => dimension_bound_N_d (N a) (d a) :=
  have moller_column_decomposition := computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 1)
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 16) (computable_pow_bounded_height_framework moller_column_decomposition (computable_const_nat_bounded_height_framework 2))) (computable_mul_bounded_height_framework moller_column_decomposition (computable_pow_bounded_height_framework hN (computable_const_nat_bounded_height_framework 2))))
    (computable_mul_bounded_height_framework moller_column_decomposition hN)) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hN)) hd) (computable_const_nat_bounded_height_framework 3)).of_eq fun _ => rfl

private theorem computable_five_argument_evaluation (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => scaled_bound_N_q_d_t (N a) (q a) (d a) (t a) (u a) :=
  (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 8) (computable_add_bounded_height_framework hN (computable_const_nat_bounded_height_framework 1))) (computable_add_bounded_height_framework (computable_four_arg_op_q6 hN hq hd ht) (computable_const_nat_bounded_height_framework 1)))
    (computable_pair_evaluation hN hd)).of_eq fun _ => rfl

private theorem computability_of_polynomial_system_degree_bounds_2 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => degree_bound_formula_witt_vector_filtration_2 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_ternary_op_4 hN hq ht
  have hg := computable_ternary_op_3 hN hq ht
  have hr := computable_op_t_two_args hN ht
  (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_composition_with_d hd)
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_mul_bounded_height_framework hn hd)) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 2)) hg)
        hn))
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hg hn) hd)) hn) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hr hn) hd)) (computable_mul_bounded_height_framework hr hd))) hN) (computable_const_nat_bounded_height_framework
          1)).of_eq fun _ => rfl

private theorem computability_of_polynomial_system_degree_bounds_3 (hN : Computable N) (hd : Computable d) (hu :
    Computable u) :
    Computable fun a => factorial_bound_N_q_d_t_u (N a) (q a) (d a) (t a) (u a) :=
  (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_factorial_height_and_lattice_definitions_2 hN))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 64) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 3))) (computable_add_bounded_height_framework hu (computable_const_nat_bounded_height_framework 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem five_arg_function_computability_main : five_arg_function_computable := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_ternary_op_3 hN hq ht) (computable_op_t_two_args hN ht))
      (computable_mul_bounded_height_framework (computable_four_arg_op_q6 hN hq hd ht) hd)) hd) (computable_const_nat_bounded_height_framework 4))
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_five_argument_evaluation (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computability_of_polynomial_system_degree_bounds_2 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computability_of_polynomial_system_degree_bounds_3 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computable_const_nat_bounded_height_framework
          1))).of_eq
    fun _ => rfl

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
