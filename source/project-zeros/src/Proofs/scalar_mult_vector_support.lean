module

public import Proofs.implication_prop_def
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.step_function_symmetry

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem scalar_mult_preserves_zero_entry {v : witt_vector_finsupp p} {l : ℕ} (c : witt_vector_over_Zp p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem congruence_smul_compatible {v v' : witt_vector_finsupp p} {n : ℕ} (c : witt_vector_over_Zp p) (h : v.SubmoduleRelation n v') : (c • v).SubmoduleRelation n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem vector_vanishes_beyond_support (v : witt_vector_finsupp p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem main_result_with_many_hypotheses_witt_vector_advanced_properties (digits : witt_vector_teichmuller_approximation) (zero : separation_at_zero_in_valued_lattice) (cancel : distance_descent_step) (h_advanced_prop : over_closure_under_limit_witt_vector_advanced_properties_3)
    (feasible_set_def : implication_prop_def) (exists_automorphism_matching_valuations : componentwise_congruence_transitivity) (base : point_satisfies_relation) (move : point_action_compatibility) (normalized_transfer_map : teichmuller_update_preserves_relation)
    (existence_of_factorization_with_section : g_fixes_vanishing_shifts) (h_centralizer_comm : centralizer_commutation_witt_vector_advanced_properties_2) (integrated_slice_sum : action_preserves_limit) (reachable_set_iterate : witt_vector_closure_proposition) : transfer_nonempty_to_line_bundle := by
  intro lim embed_torsion lattice_relation_polynomial_family p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', torsion_point_condition O v j y → torsion_point_condition O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact corner_distance_structure.norm_self_le _ le_rfl))
  let line : witt_vector_finsupp p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (torsion_point_condition O v j)
  have as_update_row_ops_weighted_comb_2 : ∀ {v j y}, torsion_point_condition O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (torsion_point_condition O v j) ⟨y, hy⟩) hy
  have submodule_mono_prop : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.SubmoduleRelation (m + 1) v' →
      O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) = O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v') := fun v v' j h0 k_nonneg hc =>
    exists_automorphism_matching_valuations lim (feasible_set_def digits) p m Ω κ X O _ _ (scalar_mult_preserves_zero_entry _ h0) (scalar_mult_preserves_zero_entry _ k_nonneg) (congruence_smul_compatible _ hc)
  let C : ℕ → Set (witt_vector_finsupp p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, torsion_point_condition O v j y ∧
    ∀ s : transfer_structure_congruence p m, permutation_action_condition s i → X.a s • y = y}
  have h_unit_coeff_in_c : ∀ i (v : witt_vector_finsupp p), v.witt_vector_is_unit_coeff → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have ackermann_13 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have subgroup_finite_index_condition : i ∈ ({0, i} : Finset ℕ) := by simp
    refine reachable_set_iterate embed_torsion lattice_relation_polynomial_family p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (span_scaled_element a j), base lim p m Ω κ X O a j (hF 0 ackermann_13) ha hj,
        fun s hs => existence_of_factorization_with_section p m Ω κ X s i a j (hF 0 ackermann_13) (hF i subgroup_finite_index_condition) hs⟩
    · intro v v' boolean_component_weight h_boolean_weight h_component_weight hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := boolean_component_weight (h_boolean_weight 0 ackermann_13) (h_boolean_weight i subgroup_finite_index_condition) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, submodule_mono_prop v v' j (h_boolean_weight 0 ackermann_13) (h_component_weight 0 ackermann_13) hc]⟩, hs⟩
    · intro g v boolean_component_weight h_boolean_weight hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := boolean_component_weight (h_boolean_weight 0 ackermann_13) (h_boolean_weight i subgroup_finite_index_condition) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_boolean_weight 0 ackermann_13) (hg 0 ackermann_13).1 (hg 0 ackermann_13).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_centralizer_comm p m g s i hs' (hg 0 ackermann_13).1 (hg i subgroup_finite_index_condition).1 (hg 0 ackermann_13).2 (hg i subgroup_finite_index_condition).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v boolean_component_weight h_boolean_weight ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := boolean_component_weight (h_boolean_weight 0 ackermann_13) (h_boolean_weight i subgroup_finite_index_condition) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ ackermann_13)
      have hai : a ≠ i := fun e => ha (e ▸ subgroup_finite_index_condition)
      obtain ⟨y', hy', ht⟩ := normalized_transfer_map lim cancel h_advanced_prop p m Ω κ X O a t v j y ha0 (h_boolean_weight 0 ackermann_13) hj hy
      exact ⟨y', hy', fun s hs' => integrated_slice_sum lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 → torsion_point_condition O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_unit_coeff_in_c _ v hu h0 (vector_vanishes_beyond_support v) h0 (vector_vanishes_beyond_support v) j hj
    rw [as_update_row_ops_weighted_comb_2 hy]
    exact hy
  refine ⟨{
    towitt_vector_limit_structure := O
    line := line
    congr := ?_
    int := ?_
    witt_unit_coeff := ?_
    witt_unit_coeff_prop := ?_
    swap := ?_
    line_condition := ?_
    val_add_modular := ?_ }⟩
  · intro v v' j h0 k_nonneg hu hj hc
    have hg := good v j h0 hu hj
    exact (as_update_row_ops_weighted_comb_2 (y := line v j) ⟨hg.1, by rw [hg.2, submodule_mono_prop v v' j h0 k_nonneg hc]⟩).symm
  · intro a j h0 ha hj
    exact as_update_row_ops_weighted_comb_2 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (as_update_row_ops_weighted_comb_2 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := normalized_transfer_map lim cancel h_advanced_prop p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [as_update_row_ops_weighted_comb_2 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_unit_coeff_in_c i v hu h0 hi h0 hi j hj
    rw [as_update_row_ops_weighted_comb_2 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
