import Proofs.derivation_eigenspace_decomposition
import Proofs.derivation_transcendental_adjoin

set_option autoImplicit false
namespace derivation_approximation_framework.derivation_vanishing_ideal

theorem to_int_finsupp (sub : derivation_approximation_framework.subgroup_from_local_data) (rat : derivation_approximation_framework.homomorphism_height_bound) (to_function : derivation_approximation_framework.main_height_theorem_statement) : derivation_approximation_framework.derivation_matrix_scalar := by
  intro F K _ _ _ _ r ψ B μ δ gt holds_commutation_under_algebra_map li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := exists_derivation_extending j fr.1 δ
  exact gl_one_section_exists j fr.1 ((to_function.1 F (AlgebraicClosure F) L K j gt.1 holds_commutation_under_algebra_map fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, prod_type_decidable⟩ => transcendental_adjoin_proper j sub rat gt fr.1 K₀ t tr prod_type_decidable

end derivation_approximation_framework.derivation_vanishing_ideal
