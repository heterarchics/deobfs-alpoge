import Proofs.valuation_intermediate_field
import Proofs.finite_alg_hom_equiv
set_option autoImplicit false

namespace derivation_approximation_framework.finite_alg_hom_equiv
theorem map : derivation_approximation_framework.final_implication_chain_derivation_approximation_framework_3 := by
  intro sub intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz witt_vector_finite_automorphism_implication k K W _ _ _ _ _ _ _ f g
  have := witt_vector_finite_automorphism_implication k W inferInstance g
  refine fin ((intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (FG_preserved_under_equiv φ.equivFieldRange g.1) (adjoin_algebraic_of_algebraically_independent φ.equivFieldRange)
end derivation_approximation_framework.finite_alg_hom_equiv
