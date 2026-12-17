module
public import Proofs.witt_vector_approximation_5

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_map_commute

theorem witt_vector_map_commutes_with_algebra_map {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end witt_vector_map_commute

theorem witt_vector_map_commutes_corollary : witt_vector_map_commute := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [weighted_object_construction, companion_matrix_2x2, valuation_weight_filtration.multiplicative_action_instance, valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, Matrix.mulVec, dotProduct, triplet_structure.map, Fin.sum_univ_two]
  · simp [weighted_object_construction, companion_matrix_2x2, valuation_weight_filtration.multiplicative_action_instance, valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, Matrix.mulVec, dotProduct, triplet_structure.map, Fin.sum_univ_two,
      witt_vector_map_commute.witt_vector_map_commutes_with_algebra_map]
    ring

end bounded_height_framework.height_bound_framework.witt_approximation_core
