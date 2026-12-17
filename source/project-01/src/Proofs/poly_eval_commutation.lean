import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

namespace eval_polynomial_commute

theorem height_matrix_entry {s r : ℕ} {φ γ R : Type} [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (c : γ → R)
    (x : variable_index_type_polynomial_variable_generators s r φ → R) (z : subadditive_bound_class s r φ R)
    (hν : ∀ l k, z.ν l k = ring_hom_from_pq c x (var_generator l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    ring_hom_from_pq c x (P.extend_derivations_to_adjoin (variable_bundle (γ := γ)) j l k) = P.extend_derivations_to_adjoin z j l k := by
  unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
  split_ifs <;> simp [variable_bundle, hν]

end eval_polynomial_commute

theorem structural_result : eval_polynomial_commute := by
  intro s r φ γ R _ P c x z hν
  refine ⟨eval_polynomial_commute.height_matrix_entry P c x z hν, fun j => ?_⟩
  rw [determinant_polynomial_polynomial_variable_generators, RingHom.map_det]
  congr 1
  ext a b
  simp [eval_polynomial_commute.height_matrix_entry P c x z hν]

end bounded_height_framework_2.witt_vector_valuation_filtration
