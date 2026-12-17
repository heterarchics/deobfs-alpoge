import Proofs.abelian_variety_heights
import Proofs.height_invariance
set_option autoImplicit false

open theta_abelian_variety_heights.P.height_invariance_and_tuple_bounds in
theorem theta_abelian_variety_heights.P.height_axioms_from_logheight_formula (he : theta_abelian_variety_heights.height_logheight_formula) : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ theta_abelian_variety_heights.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨to_nat_primrec (h := @theta_abelian_variety_heights.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ sum_is_type_fn (h := @theta_abelian_variety_heights.ht) he x' n, conjugate_clm (h := @theta_abelian_variety_heights.ht) he x, matrix_power (h := @theta_abelian_variety_heights.ht) he x y, extended_model (h := @theta_abelian_variety_heights.ht) he x,
    pointwise_subset_of_family_eq (h := @theta_abelian_variety_heights.ht) he x y, pattern_combine_with_sequence (h := @theta_abelian_variety_heights.ht) he x y, fun a => linear_form_shift (h := @theta_abelian_variety_heights.ht) he x fun p => a p.1 p.2⟩
