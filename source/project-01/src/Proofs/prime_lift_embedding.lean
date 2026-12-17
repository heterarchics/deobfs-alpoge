import Proofs.ring_hom_finite_rank_bound
import Proofs.padic_valuation_ring_hom_bound
import Proofs.embedding_finite_bound

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem prime_lift_factorization_implies_embedding : main_implication_with_prime_lift := fun prime lift _ _ _ =>
  ⟨fun P s => ring_hom_cardinality_bounded_by_finite_rank P s, fun P => number_field_embedding_finite_set_bound lift P,
    fun P a s ha hs => card_bound_by_padic_valuation prime P a s ha hs⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
