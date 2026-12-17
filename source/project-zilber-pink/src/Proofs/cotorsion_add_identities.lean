module

public import Proofs.antipodal_normed_cone

@[expose] public section


open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' m m' x y : X}

private theorem add_comm_with_cotorsion_element (hn : n ⊞₂ n' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [op_commutativity (x ⊞₂ n) y, ← valid_params_probabilistic_independence_bounds.shift_associativity hn ny iterate_99, op_commutativity y x]

theorem valid_params_probabilistic_independence_bounds.parallelogram_law_multilinear_form_constructions (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y)
    (max_bound_bounded_arithmetic_instances_3_2 : valid_params_probabilistic_independence_bounds m m' x) (my : valid_params_probabilistic_independence_bounds m m' y) (basis_product : valid_params_probabilistic_independence_bounds m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← valid_params_probabilistic_independence_bounds.shift_associativity hm (valid_params_probabilistic_independence_bounds.box hm max_bound_bounded_arithmetic_instances_3_2 basis_product) my, add_comm_with_cotorsion_element hn iterate_99 ny,
    valid_params_probabilistic_independence_bounds.shift_associativity hm (valid_params_probabilistic_independence_bounds.box hm max_bound_bounded_arithmetic_instances_3_2 my) basis_product]

theorem valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation (hn : n ⊞₂ n' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [op_commutativity]
  have sum_of_coefficients : valid_params_probabilistic_independence_bounds n' n n := (zero_mem_congruence_set_proved hn).symm
  rw [← valid_params_probabilistic_independence_bounds.shift_associativity hn' (valid_params_probabilistic_independence_bounds.box hn' iterate_99.symm sum_of_coefficients) ny.symm, add_comm_with_cotorsion_element hn iterate_99 ny,
    valid_params_probabilistic_independence_bounds.of_stab hn (valid_params_probabilistic_independence_bounds.box hn iterate_99 ny)]

theorem valid_params_probabilistic_independence_bounds.weight_subadditivity_product (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y)
    (nm : valid_params_probabilistic_independence_bounds n n' m) (max_bound_bounded_arithmetic_instances_3_2 : valid_params_probabilistic_independence_bounds m m' x) (my : valid_params_probabilistic_independence_bounds m m' y) (basis_product : valid_params_probabilistic_independence_bounds m m' n) :
    fin_sum_inclusion (x ⊞₂ n) (y ⊞₂ m) = fin_sum_inclusion x y + fin_sum_inclusion n y + (fin_sum_inclusion x m + fin_sum_inclusion n m) := by
  rw [valid_params_probabilistic_independence_bounds.additive_pairing hm my (valid_params_probabilistic_independence_bounds.box hm max_bound_bounded_arithmetic_instances_3_2 basis_product), hermitian_trace_form_symmetric (x ⊞₂ n) y, hermitian_trace_form_symmetric (x ⊞₂ n) m,
    valid_params_probabilistic_independence_bounds.additive_pairing hn iterate_99 ny, valid_params_probabilistic_independence_bounds.additive_pairing hn iterate_99 nm, hermitian_trace_form_symmetric y x, hermitian_trace_form_symmetric y n, hermitian_trace_form_symmetric m x, hermitian_trace_form_symmetric m n]

end entropy_decomposition_determinant.normed_smul_metric_space
