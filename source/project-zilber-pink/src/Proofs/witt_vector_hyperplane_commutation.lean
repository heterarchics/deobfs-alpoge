import Proofs.witt_vector_point_relation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p m : ℕ}

private lemma single_k_in_hyperplane_l {k l : ℕ} (exists_compatible_beta : k ≠ l) : (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m) ∈ hyp (1 : transfer_structure_congruence p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 exists_compatible_beta, rfl⟩

private lemma hyperplane_coord_zero {l : ℕ} {x : localization_at_prime_derivation_existence_localization p m} (hx : x ∈ hyp (1 : transfer_structure_congruence p m) l) : x l = 0 := by
  have hle : hyp (1 : transfer_structure_congruence p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have exists_compatible_beta : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [entropy_decomposition_determinant.probabilistic_independence_bounds.apply_group_element_at_index, single_finsupp_probabilistic_independence_bounds, exists_compatible_beta]
  simpa using hle hx

private lemma swap_single_action_witt_vector_advanced_properties {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : localization_at_prime_derivation_existence_localization p m) = c • single_finsupp_probabilistic_independence_bounds k := by simp [single_finsupp_probabilistic_independence_bounds]
  rw [hk, map_smul, hs k]
  simp [single_finsupp_probabilistic_independence_bounds]

private lemma fix_on_vanishing_vectors {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) {x : localization_at_prime_derivation_existence_localization p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [swap_single_action_witt_vector_advanced_properties hs, Equiv.swap_apply_of_ne_of_ne transition_matrix_existence hki]

private lemma commute_on_basis_vectors {g s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) (hg0 : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0)
    (hgi : g.1 (single_finsupp_probabilistic_independence_bounds i) = single_finsupp_probabilistic_independence_bounds i) (height_bound_with_discriminant_height_and_lattice_definitions : map_submodule_by_linear g (hyp 1 0) = hyp 1 0) (hhi : map_submodule_by_linear g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (single_finsupp_probabilistic_independence_bounds k)) = g.1 (s.1 (single_finsupp_probabilistic_independence_bounds k)) := by
  by_cases transition_matrix_existence : k = 0
  · subst transition_matrix_existence
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_in_hyp : g.1 (single_finsupp_probabilistic_independence_bounds k) ∈ hyp (1 : transfer_structure_congruence p m) 0 := by
    rw [← height_bound_with_discriminant_height_and_lattice_definitions]; exact Submodule.mem_map_of_mem (single_k_in_hyperplane_l transition_matrix_existence)
  have h_in_hyp_image : g.1 (single_finsupp_probabilistic_independence_bounds k) ∈ hyp (1 : transfer_structure_congruence p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (single_k_in_hyperplane_l hki)
  rw [fix_on_vanishing_vectors hs (hyperplane_coord_zero h_in_hyp) (hyperplane_coord_zero h_in_hyp_image), hs k,
    Equiv.swap_apply_of_ne_of_ne transition_matrix_existence hki]

theorem instance_witt_vector_advanced_properties_2 : centralizer_commutation_witt_vector_advanced_properties_2 := by
  intro p _ m g s i hs hg0 hgi height_bound_with_discriminant_height_and_lattice_definitions hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : localization_at_prime_derivation_existence_localization p m) = c • single_finsupp_probabilistic_independence_bounds k := by simp [single_finsupp_probabilistic_independence_bounds]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [commute_on_basis_vectors hs hg0 hgi height_bound_with_discriminant_height_and_lattice_definitions hhi k]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
