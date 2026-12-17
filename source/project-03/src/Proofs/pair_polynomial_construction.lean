module
public import Proofs.artin_hasse_witt_vectors

@[expose] public section

noncomputable section

open Polynomial

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev gowers_sphere_energy_bounds (ι : Type) : Type := ι × ι × ι × ι

abbrev pair_with_distinct_indices (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev pair_satisfies_condition (Q : Set (gowers_sphere_energy_bounds ι)) (v : pair_with_distinct_indices ι) : Prop := tree_data_witt_verschiebung_filtration_2.reduction_problem_data Q v.1.1 v.1.2.1 v.1.2.2

abbrev pair_polynomial_construction [Fintype ι] {R : Type} [CommRing R] (r : gowers_sphere_energy_bounds ι → R) (v : pair_with_distinct_indices ι) : R[X] :=
  tree_data_witt_verschiebung_filtration_2.teichmuller_polynomial r v.1.1 v.1.2.1 v.1.2.2

theorem pair_polynomial_map_ring_hom [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : gowers_sphere_energy_bounds ι → R) (v : pair_with_distinct_indices ι) : pair_polynomial_construction (fun q => f (r q)) v = (pair_polynomial_construction r v).map f := by
  simp only [pair_polynomial_construction, tree_data_witt_verschiebung_filtration_2.teichmuller_polynomial, tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem exists_pair_from_large_finset_satisfies_condition {Q : Set (gowers_sphere_energy_bounds ι)} {A : Finset ι} {i : ι} (h : tree_data_witt_verschiebung_filtration_2.recursive_splitting_tree Q A i) (hA : 2 ≤ A.card) :
    ∃ v, pair_satisfies_condition Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure combined_properties_bundle_structure : Prop where
  monotone_group_prop : tree_data_witt_verschiebung_filtration_2.main_witt_vector_theorem_polynomial_filtration_monotone_multiplicative_group
  poly_filtration_mono : tree_data_witt_verschiebung_filtration_2.witt_vector_unit_factorization_coefficient_identity_polynomial_filtration_monotone_multiplicative_group_2
  vandermonde_bound : tree_data_witt_verschiebung_filtration_2.nonarchimedean_vandermonde_bound_special
  abs_value_injective_bound : tree_data_witt_verschiebung_filtration_2.injective_absolute_value_bound
  log_bound_exponent : tree_data_witt_verschiebung_filtration_2.log_bound_integer_exponent
  filtration_height_bound : tree_data_witt_verschiebung_filtration_2.number_field_height_bound_polynomial_filtration_monotone_multiplicative_group
  combined_exp_bound : tree_data_witt_verschiebung_filtration_2.combined_exponential_bounds_polynomial_filtration_monotone_multiplicative_group

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
