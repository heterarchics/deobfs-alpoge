module

public import Proofs.antipodal_normed_cone

@[expose] public section


open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' m m' x y : X}

private theorem add_comm_with_cotorsion_element (hn : n ⊞₂ n' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [op_commutativity (x ⊞₂ n) y, ← valid_params_probabilistic_independence_bounds.associativity_x hn ny iterate_99, op_commutativity y x]

theorem valid_params_probabilistic_independence_bounds.swap_additivity (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y)
    (height_max_height_cardinality_instances : valid_params_probabilistic_independence_bounds m m' x) (my : valid_params_probabilistic_independence_bounds m m' y) (model_from_valuation_and_family : valid_params_probabilistic_independence_bounds m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← valid_params_probabilistic_independence_bounds.associativity_x hm (valid_params_probabilistic_independence_bounds.box hm height_max_height_cardinality_instances model_from_valuation_and_family) my, add_comm_with_cotorsion_element hn iterate_99 ny,
    valid_params_probabilistic_independence_bounds.associativity_x hm (valid_params_probabilistic_independence_bounds.box hm height_max_height_cardinality_instances my) model_from_valuation_and_family]

theorem valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation (hn : n ⊞₂ n' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [op_commutativity]
  have sum_of_coefficients : valid_params_probabilistic_independence_bounds n' n n := (xor_zero_implies_opposite_elements hn).symm
  rw [← valid_params_probabilistic_independence_bounds.associativity_x hn' (valid_params_probabilistic_independence_bounds.box hn' iterate_99.symm sum_of_coefficients) ny.symm, add_comm_with_cotorsion_element hn iterate_99 ny,
    valid_params_probabilistic_independence_bounds.of_stab hn (valid_params_probabilistic_independence_bounds.box hn iterate_99 ny)]

theorem valid_params_probabilistic_independence_bounds.weight_subadditivity_product (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (iterate_99 : valid_params_probabilistic_independence_bounds n n' x) (ny : valid_params_probabilistic_independence_bounds n n' y)
    (nm : valid_params_probabilistic_independence_bounds n n' m) (height_max_height_cardinality_instances : valid_params_probabilistic_independence_bounds m m' x) (my : valid_params_probabilistic_independence_bounds m m' y) (model_from_valuation_and_family : valid_params_probabilistic_independence_bounds m m' n) :
    inner_product_form (x ⊞₂ n) (y ⊞₂ m) = inner_product_form x y + inner_product_form n y + (inner_product_form x m + inner_product_form n m) := by
  rw [valid_params_probabilistic_independence_bounds.additive_pairing hm my (valid_params_probabilistic_independence_bounds.box hm height_max_height_cardinality_instances model_from_valuation_and_family), inner_symm_normed_cone_structure (x ⊞₂ n) y, inner_symm_normed_cone_structure (x ⊞₂ n) m,
    valid_params_probabilistic_independence_bounds.additive_pairing hn iterate_99 ny, valid_params_probabilistic_independence_bounds.additive_pairing hn iterate_99 nm, inner_symm_normed_cone_structure y x, inner_symm_normed_cone_structure y n, inner_symm_normed_cone_structure m x, inner_symm_normed_cone_structure m n]

end entropy_decomposition_determinant.normed_smul_metric_space
