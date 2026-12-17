import Proofs.witt_teichmuller_approx
import Proofs.dense_subring_character
import Proofs.torsion_permutation_conditions

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def permutation_action_level_transfer : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (Λ : witt_vector_line_structure X) (s : transfer_structure_congruence p m) (i : ℕ)
  (v : witt_vector_finsupp p) (j : ℕ), permutation_action_condition s i → v 0 = 0 → v i = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
  X.Over {N | condition_at_index 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i) (m + 1 - j))) ⊞₂ X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds i)) =
      X.a s • Λ.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds i))

def exists_straight_line : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : transfer_structure_congruence p m, permutation_action_condition s i

def ghost_map_reduce_witt_coefficients : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (i : ℕ), v 0 = 0 →
  g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_submodule_by_linear g (hyp 1 0) = hyp 1 0 → v.witt_vector_is_unit_coeff →
  (witt_vector_group_action g v) 0 = 0 ∧ (witt_vector_group_action g v).witt_vector_is_unit_coeff ∧ ((∀ l, v l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0) → (witt_vector_group_action g v) i = 0) ∧
    ∀ c : witt_vector_over_Zp p, witt_vector_group_action g (c • v) = c • witt_vector_group_action g v

def renaming_independence : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) (L : Finset ℕ),
  ∃ i ∉ L, loc_action h (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds i) ∧ ∀ x : W.M.F, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} x → h • x = x

def membership_of_shifted_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → base_change_data p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k)) ∧
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)))

def equivariant_shift_consistency : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → base_change_data p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) (a a' : localization_at_prime_derivation_existence_localization p m) (j : ℕ), is_initial_value a → is_initial_value a' → j ≤ m + 1 → loc_action h (theta_specialization ι a) = theta_specialization ι a' →
    h • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two a j) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two a' j)

def exists_basis_decomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : witt_vector_finsupp p),
  ∃ u : List (localization_at_prime_derivation_existence_localization p m × positive_valuation_set p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • single_finsupp_probabilistic_independence_bounds k) ∧
    (witt_vector_word_sum u).SubmoduleRelation (m + 1) w

def finsupp_single_eq_smul_basis : Prop := witt_vector_teichmuller_approximation → exists_basis_decomposition

def teichmuller_cocycle_properties : Prop := hyp_one_meet_low → equivariant_shift_consistency → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → base_change_data p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ)
  (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ), (∀ N, fg_or_eventually N → transported_element hφ (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) →
  ∀ (h : exists_renaming_subgroup) (g s : transfer_structure_congruence p m) (i E : ℕ) (u : List (localization_at_prime_derivation_existence_localization p m × positive_valuation_set p)), permutation_action_condition s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ loc_action h (theta_specialization ι l.1) = theta_specialization ι (g.1 l.1)) →
    loc_action h (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds i) → (∀ x : W.M.F, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} x → h • x = x) →
    h • transported_element hφ (X.a s • X.nat_poly_bound_growth_bound_predicates E u) = transported_element hφ (X.a s • X.nat_poly_bound_growth_bound_predicates E (u.map fun l => (g.1 l.1, l.2)))

def equivariant_action_on_point : Prop := p_adic_separation_and_convergence → exists_basis_decomposition → teichmuller_cocycle_properties → hyp_one_meet_low → equivariant_shift_consistency → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → base_change_data p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ)
  (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ), (∀ N, fg_or_eventually N → transported_element hφ (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) →
  ∀ (O : witt_vector_limit_structure X) (h : exists_renaming_subgroup) (g s : transfer_structure_congruence p m) (i : ℕ) (w : witt_vector_finsupp p), permutation_action_condition s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_submodule_by_linear g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0 ∧ loc_action h (theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)) = theta_specialization ι (g.1 (single_finsupp_probabilistic_independence_bounds l))) →
    loc_action h (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds i) → (∀ x : W.M.F, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} x → h • x = x) →
    h • transported_element hφ (X.a s • O.pt w) = transported_element hφ (X.a s • O.pt (witt_vector_group_action g w))

def local_relation_equivalence : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → base_change_data p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ)
  (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ), (∀ N, fg_or_eventually N → transported_element hφ (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : filtration_pair W.M), X.Over {N | condition_at_index 1 i N} y → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} n.up →
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} n.bounded_of_succ → n.good_matrix_predicate (transported_element hφ y)

def additive_and_stabilizing_action : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (h : exists_renaming_subgroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : filtration_pair W.M) (x : W.M.F), h • n.up = n.up → h • n.bounded_of_succ = n.bounded_of_succ → n.good_matrix_predicate x → n.good_matrix_predicate (h • x)

def equality_from_valuation_closeness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → base_change_data p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : filtration_pair W.M, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} n.up → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} n.bounded_of_succ →
      n.good_matrix_predicate x ∧ n.good_matrix_predicate y) →
    (x ⊞₂ S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k)) ⊞₂ S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) =
      (y ⊞₂ S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k)) ⊞₂ S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) → x = y

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
