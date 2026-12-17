import Proofs.root_height_bound_4
import Proofs.computable_height_ops
import Proofs.primrec_computability
import Proofs.degree_bound_computability_2
import Proofs.tower_bound_growth

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open bounded_height_framework bounded_height_framework.D bounded_height_framework.E

section
variable {α : Type} [Primcodable α]

private theorem computable_sub_diophantine_approximation_bounds_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_binary_op_on_a_N {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => expanded_degree_bound (a x) (N x) :=
  computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 8) ha) (computable_pow_bounded_height_framework hN (computable_const_nat_bounded_height_framework 2))) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) (computable_const_nat_bounded_height_framework 2)))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) ha) (computable_sub_diophantine_approximation_bounds_3 hN (computable_const_nat_bounded_height_framework 1)))

theorem computable_ternary_op_on_a_N_d {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => total_degree_bound_root_height_bound_homogenization (a x) (N x) (d x) :=
  computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_add_bounded_height_framework hd (computable_const_nat_bounded_height_framework 1))) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_binary_op_on_a_N ha hN)
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 100) (computable_pow_bounded_height_framework ha (computable_const_nat_bounded_height_framework 2))) (computable_pow_bounded_height_framework hN (computable_const_nat_bounded_height_framework 4)))) (computable_const_nat_bounded_height_framework 5))

theorem computable_complex_composite_bound {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable combined_degree_bound_bounded_height_framework)
    (h_entropy_bound_5 : Computable (fun q : ℕ × ℕ × ℕ => sigma_embedding_s_component q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => composite_bound_def B combined_degree_bound_bounded_height_framework sigma_embedding_s_component (a x) (N x) (d x) := by
  have hs : Computable fun x => combined_degree_bound_bounded_height_framework (total_degree_bound_root_height_bound_homogenization (a x) (N x) (d x)) :=
    hO.comp (computable_ternary_op_on_a_N_d ha hN hd)
  have hb := hB.comp hs
  exact computable_mul_bounded_height_framework (h_entropy_bound_5.comp (ha.pair (hN.pair hd)))
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework hb (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hb (computable_const_nat_bounded_height_framework 1)) hs)) (computable_const_nat_bounded_height_framework 1))

private theorem computable_degree_bound_formula_v2 {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => degree_bound_formula_root_height_bound_homogenization_3 (a x) (N x) (d x) :=
  computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hN (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 2))) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) hN) (computable_const_nat_bounded_height_framework 1))

private theorem computable_shift_bound_param {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => shift_bound_param (a x) (N x) (d x) :=
  computable_add_bounded_height_framework hd (computable_mul_bounded_height_framework hN (computable_mul_bounded_height_framework ha (computable_sub_diophantine_approximation_bounds_3 hN (computable_const_nat_bounded_height_framework 1))))

private theorem computable_degree_bound_param {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => degree_bound_param (a x) (N x) (d x) :=
  computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) (computable_const_nat_bounded_height_framework 2)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_shift_bound_param ha hN hd) hd) (computable_const_nat_bounded_height_framework 2))

private theorem computable_degree_count_formula {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => degree_count_formula (a x) (N x) :=
  computable_add_bounded_height_framework (computable_mul_bounded_height_framework hN (computable_sub_diophantine_approximation_bounds_3 (computable_mul_bounded_height_framework ha hN) (computable_const_nat_bounded_height_framework 1)))
    (computable_mul_bounded_height_framework hN (computable_mul_bounded_height_framework ha (computable_sub_diophantine_approximation_bounds_3 hN (computable_const_nat_bounded_height_framework 1))))

private theorem computable_degree_bound_formula_root_height_bound_homogenization {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => degree_bound_formula_root_height_bound_homogenization_2 (a x) (N x) (d x) := by
  have hS : Computable fun x => house_bound_coefficient_root_height_bounds_3 (a x) (N x) :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 64) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hN (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 6)))
      (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework k) hN) (computable_const_nat_bounded_height_framework 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework k) ha) hN) (computable_const_nat_bounded_height_framework 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_sub_diophantine_approximation_bounds_3 hN (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 1)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) (computable_const_nat_bounded_height_framework 1))
  have hR : Computable fun x => matrix_col_count_a (a x) (N x) := computable_add_bounded_height_framework hN1 (hcols 2)
  have hY : Computable fun x => matrix_col_count_b (a x) (N x) := computable_add_bounded_height_framework hN1 hN1
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (hcols 3) hR)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hS (hcols 3)) hR) (computable_const_nat_bounded_height_framework 3)))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (hcols 2) hY)) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hS (hcols 2)) hY) (computable_const_nat_bounded_height_framework 3)))

end

private theorem computable_tuple_projections : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem tower_bound_is_computable : Computable tower_bound_multivariate_polynomial_homogeneous :=
  tower_bound_primrec_multivariate_polynomial_homogeneous.to_comp

theorem computable_wrapped_op (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ)
    (cq_ne_zero : Computable fun q : ℕ × ℕ × ℕ => int_to_rat_coe q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => compose_weighted_eval_height_function int_to_rat_coe q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_tuple_projections
  have hr := computable_degree_bound_formula_v2 (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 q.1 q.2.1 q.2.2 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework hr (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_nat_bounded_height_framework 1) hN) (computable_degree_bound_param ha hN hd))) (computable_const_nat_bounded_height_framework 1))
      (computable_shift_bound_param ha hN hd)) (computable_degree_bound_param ha hN hd)
  have hs := computable_degree_count_formula ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 q.1 q.2.1 q.2.2 :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hs) (computable_const_nat_bounded_height_framework 2)))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework hr (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) hN) ha) (computable_const_nat_bounded_height_framework 6))) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) hs))
        (computable_const_nat_bounded_height_framework 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bound_homogenization_3 q.1 q.2.1 q.2.2 :=
    computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_nat_bounded_height_framework 1) (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) (computable_mul_bounded_height_framework hN (computable_mul_bounded_height_framework ha (computable_sub_diophantine_approximation_bounds_3 hN (computable_const_nat_bounded_height_framework 1))))))
      (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_mul_bounded_height_framework hr (computable_add_bounded_height_framework hN (computable_const_nat_bounded_height_framework 1)))))
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hm (computable_mul_bounded_height_framework cq_ne_zero (computable_add_bounded_height_framework hm (computable_const_nat_bounded_height_framework 1)))) (computable_const_nat_bounded_height_framework 1))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hg (computable_degree_bound_formula_root_height_bound_homogenization ha hN hd)) hp) (computable_const_nat_bounded_height_framework 1)))
    (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 4) (computable_binary_op_on_a_N ha hN)) (computable_const_nat_bounded_height_framework 4))

theorem root_height_bound_exists_root_height_bound_homogenization_2 : computable_root_height_bound := by
  obtain ⟨ha, hN, hd⟩ := computable_tuple_projections
  have cq_ne_zero : Computable fun q : ℕ × ℕ × ℕ => cubic_bound_function q.1 q.2.1 q.2.2 :=
    computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 100) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) hd) (computable_const_nat_bounded_height_framework 2)) (computable_const_nat_bounded_height_framework 3))
  exact ⟨concrete_bound_function, computable_complex_composite_bound tower_bound_is_computable
    (weak_weight_structure.computability_of_combined_degree_bound_holds weak_weight_structure.primrec2_pow_primitive_recursive_computability_2 weak_weight_structure.primcodable_arithmetic_closure_proof) (computable_wrapped_op _ cq_ne_zero) ha hN hd,
    concrete_bound_has_property⟩

end multivariate_polynomial_homogeneous.heights_valuations_kahler
