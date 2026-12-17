module

public import Proofs.path_support_pairing_algebra
public import Proofs.submodule_matrix_relation
import Proofs.kronecker_rank_compat

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)}

open submodule_rank_relation in
theorem cardinality_multiplicative_disjoint (h : rank_function_axioms r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) {I I' : Finset Nat_index_type}
    (hd : Disjoint I I') (w : tagged_ring_extension_product_data r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : submodule_matrix_relation (step_function_set path_x.filtration_data_field_galois_approximation m.F I) ι S) (hT : submodule_matrix_relation (step_function_set path_x.filtration_data_field_galois_approximation m.F I') κ T) :
    finite_strict_complete_distance.is_pow_of_succ (M := m.W.N) (S.equiv_prod T) = finite_strict_complete_distance.is_pow_of_succ S * finite_strict_complete_distance.is_pow_of_succ T := by
  obtain ⟨ρ'⟩ := matrix_norm_structure_indexed_norm_entropy_fiber.nonempty_solution_set_indexed_norm_entropy_fiber w.r
  have L := link_exists_lift (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [relation_data_indexed_norm_entropy_fiber.rel_U_K_eq_n]
  obtain ⟨W⟩ := exists_b_join _ _ _ L.le' (hfin _ _)
  obtain ⟨S', main_implication, _, _, U, hU, hS'⟩ := existence_of_span_decomposition W m h hS
  obtain ⟨T', h_indep_family_2, _, _, U', hU', hT'⟩ := exists_covering_subsets_decomposition W m h hT
  rw [L.card_eq_of_equiv_x (L.equiv_prod main_implication h_indep_family_2), L.card_eq_of_equiv_x main_implication, L.card_eq_of_equiv_x h_indep_family_2, det_mul_submodule_span W hU hU' hS' hT']

theorem admissible_path_product_multiplicativity_holds (h : rank_function_axioms r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (tagged_ring_extension_product_data r I I')) : product_multiplicativity_entropy_decomposition_determinant path_x.filtration_data_field_galois_approximation m.F :=
  fun I I' hd => submodule_rank_multiplicativity _ _ (cardinality_multiplicative_disjoint h m hd (w I I' hd).some)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
