module

public import Proofs.distance_zero_relation

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' m m' x y : X}

theorem sieve_parameter_conditions.add_add_comm_cone (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (iterate_99 : sieve_parameter_conditions n n' x) (ny : sieve_parameter_conditions n n' y)
    (interleave_sequences_transcendental_element_existence : sieve_parameter_conditions m m' x) (my : sieve_parameter_conditions m m' y) (extended_model : sieve_parameter_conditions m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← sieve_parameter_conditions.shift_assoc hm (sieve_parameter_conditions.box hm interleave_sequences_transcendental_element_existence extended_model) my, add2_comm (x ⊞₂ n), ← sieve_parameter_conditions.shift_assoc hn ny iterate_99, add2_comm y,
    sieve_parameter_conditions.shift_assoc hm (sieve_parameter_conditions.box hm interleave_sequences_transcendental_element_existence my) extended_model]

theorem sieve_parameter_conditions.equiv_addition_cancel (hn : n ⊞₂ n' = 0) (iterate_99 : sieve_parameter_conditions n n' x) (ny : sieve_parameter_conditions n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (add2_comm _ _).trans hn
  rw [sieve_parameter_conditions.add_add_comm_cone hn hn' iterate_99 ny iterate_99.symm ny.symm (zero_mem_congruence_set hn).symm, hn, infop_zero_right]

theorem sieve_parameter_conditions.equiv_addition_expansion (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (iterate_99 : sieve_parameter_conditions n n' x) (ny : sieve_parameter_conditions n n' y)
    (nm : sieve_parameter_conditions n n' m) (interleave_sequences_transcendental_element_existence : sieve_parameter_conditions m m' x) (my : sieve_parameter_conditions m m' y) (extended_model : sieve_parameter_conditions m m' n) :
    inner_product_form (x ⊞₂ n) (y ⊞₂ m) = inner_product_form x y + inner_product_form n y + (inner_product_form x m + inner_product_form n m) := by
  rw [sieve_parameter_conditions.inner_add_le_right hm my (sieve_parameter_conditions.box hm interleave_sequences_transcendental_element_existence extended_model), dist_symm_normed_cone_structure _ y, dist_symm_normed_cone_structure _ m, sieve_parameter_conditions.inner_add_le_right hn iterate_99 ny, sieve_parameter_conditions.inner_add_le_right hn iterate_99 nm,
    dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure m, dist_symm_normed_cone_structure m]

end entropy_decomposition_determinant.normed_smul_metric_space
