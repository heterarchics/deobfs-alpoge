module

public import Proofs.vandermonde_row_invariance
public import Proofs.p_adic_approximation_distance
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace group_action_laws

theorem rename_mul {Γ : Type} (a b : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_action (a * b) Z = loc_action a (loc_action b Z) := by
  rfl

theorem group_action_cancel {Γ : Type} (a : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_action a⁻¹ (loc_action a Z) = Z := by
  rw [← rename_mul, inv_mul_cancel]
  rfl

end group_action_laws

open group_action_laws in
theorem line_action_compatibility_holds : group_action_laws := by
  intro factorization_eq p _ _ W _ D S U lam m hU hUI h_theta_param_2 R h h' g v j cons_le_sum_pairs hvu hj hg0 hgh h_aeval_eq_5
  have key := factorization_eq instance_of_algebraic_number_theory_minkowski p W D S U lam m hU hUI h_theta_param_2 (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val cons_le_sum_pairs hvu hj hg0 hgh (fun l hl => by rw [rename_mul, h_aeval_eq_5 l hl, group_action_cancel])
  rw [← key, smul_smul, mul_inv_cancel_left]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
