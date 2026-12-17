module
public import Proofs.measure_convolution_construction
public import Proofs.cone_sequence_construction
public import Proofs.finite_product_relation
public import Proofs.cone_separation_identity
public import Proofs.cone_eval_mod_p
public import Proofs.zmod_gauss_sum_decomposition_2
public import Proofs.low_filtration_height
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finset_sum_pair_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace open_subset_property_transfer

theorem depends_on_finite_set_open_subset_property_transfer : DependsOn (index_split (p := p) ι r) ((character_set_range (p ^ (0 + 1)) ι (r + 1) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' h
  funext l
  exact dep_on_indexed_element (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := character_set_range (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem property_holds_on_open_subset (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (0 + 1)) ι (r + 1)) (def_height_bounds_and_constructions_3 S U lam ι r v) := by
  have h1 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (0 + 1)) ι (r + 1)) (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v) :=
    stabilizer_of_coloring.indep_implies_determined (cone_eval_is_nonneg S (open_subset_x hW hUo hUI) construction_cone_separation_and_measure_2 v) depends_on_finite_set_open_subset_property_transfer
  have h2 := (S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)).2.2
  exact (indexed_fixed_set_nonempty_closed _).1.box _ h1 _ ((indexed_fixed_set_nonempty_closed _).1.smul _ _ h2)

theorem property_holds_on_open_subset_2 (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    is_nonpositive_on_special_set (def_height_bounds_and_constructions_3 S U lam ι r v) := by
  obtain ⟨h_le_two_s_minus_t, hN, hL⟩ := S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)
  have z_not_in_lattice : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (0 + 1)) ι (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) :=
    low_filtration_decomposition.cone_membership_at_low_bound S h_theta_param_2.pf le_rfl
  have h_kappa_in_set : is_nonpositive_on_special_set (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) := by
    rw [low_filtration_decomposition.low_as_finset_sup S h_theta_param_2.pf]
    exact (low_filtration_decomposition.partial_sum_independence_and_support (fun l => low_filtration_decomposition.g_output_in_cone S h_theta_param_2.pf (low_filtration_decomposition.v_d_is_independent_set l)) (r + 1)).1
  exact (normed_add_smul_orthogonal_both (modular_pair_constructions.symmetry_of_condition h_le_two_s_minus_t) ⟨hN, ⟨_, hL⟩⟩ ⟨h_kappa_in_set, ⟨_, z_not_in_lattice⟩⟩
    (cone_eval_is_integral S (open_subset_x hW hUo hUI) construction_cone_separation_and_measure_2 v) (open_set_relation_iteration S hW hUo hUI h_theta_param_2 v) _).1

end open_subset_property_transfer

open open_subset_property_transfer in
theorem separation_under_open_subset (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {u v : option_int_type} (huv : option_int_type.mk_word p u ≠ option_int_type.mk_word p v) {y : W.M.F}
    (hy : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (def_height_bounds_and_constructions_3 S U lam ι r u) (def_height_bounds_and_constructions_3 S U lam ι r v) y :=
  (orthogonal_in_cone_inner_product_zero (cone_separation_property_cone_separation_and_measure S hW hUo hUI h_theta_param_2 huv)
    ⟨property_holds_on_open_subset_2 S hW hUo hUI h_theta_param_2 u, modular_pair_constructions.membership_iff_modular_pair_constructions.2 (property_holds_on_open_subset S hW hUo hUI h_theta_param_2 u)⟩
    ⟨property_holds_on_open_subset_2 S hW hUo hUI h_theta_param_2 v, modular_pair_constructions.membership_iff_modular_pair_constructions.2 (property_holds_on_open_subset S hW hUo hUI h_theta_param_2 v)⟩ hy).1

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
