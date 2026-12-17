module

public import Proofs.witt_vector_shift
public import Proofs.witt_vector_decomposition
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.cone_isometry_preservation

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem scalar_mul_preserves_zero_witt_vector_advanced_properties_2 {p : ℕ} [Fact p.Prime] {v : witt_vector_finsupp p} {l : ℕ} (c : witt_vector_over_Zp p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem scalar_mul_nonzero_implies_nonzero {p : ℕ} [Fact p.Prime] {v : witt_vector_finsupp p} {l : ℕ} {c : witt_vector_over_Zp p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (scalar_mul_preserves_zero_witt_vector_advanced_properties_2 c e)

theorem line_bundle_action_property_witt_vector_advanced_properties (tail_span : permutation_action_level_transfer) (h_index_swap_equiv : exists_straight_line) (h_witt_coefficients : ghost_map_reduce_witt_coefficients) (fname : renaming_independence)
    (h_majorant : membership_of_shifted_vectors) (h_equivariant_shift : equivariant_shift_consistency) (feasible_set_def : exists_basis_decomposition) (h_teichmuller_cocycle : teichmuller_cocycle_properties) (scalar_invariance : equivariant_action_on_point)
    (hz : hyp_one_meet_low) (h_local_relation_equiv : local_relation_equivalence) (h_additive_stabilizing : additive_and_stabilizing_action) (h_val_eq_from_close : equality_from_valuation_closeness) : line_bundle_action_property_algebraic_number_theory_minkowski := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh alg_hom_result
  obtain ⟨i, ik_le_jk_plus_lk, h_homogeneous, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (single_finsupp_probabilistic_independence_bounds l)).support))
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := fun e => ik_le_jk_plus_lk (e ▸ Finset.mem_insert_self _ _)
  have tendsto_v : v i = 0 := by
    by_contra kernel_nonzero_2
    exact ik_le_jk_plus_lk (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 kernel_nonzero_2)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0 := fun l hl => by
    by_contra kernel_nonzero_2
    exact ik_le_jk_plus_lk (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 kernel_nonzero_2⟩)))
  obtain ⟨s, hs⟩ := h_index_swap_equiv p m i
  obtain ⟨k_nonneg, hu', hi', aeval_scaling_homogeneous_norm_and_integral_dependence⟩ := h_witt_coefficients p m g v i h0 hg0 hgh hu
  obtain ⟨normalized_valuation_ratio_core_diophantine_approximation, e1⟩ := tail_span p m Ω κ X Λ s i v j hs h0 tendsto_v hu hj
  obtain ⟨over_k_op, e2⟩ := tail_span p m Ω κ X Λ s i (witt_vector_group_action g v) j hs k_nonneg (hi' hgi) hu' hj
  have orbit_action := scalar_invariance lim feasible_set_def h_teichmuller_cocycle hz h_equivariant_shift p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.towitt_vector_limit_structure h g s i
    ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi (scalar_mul_preserves_zero_witt_vector_advanced_properties_2 _ h0) (scalar_mul_preserves_zero_witt_vector_advanced_properties_2 _ tendsto_v) hg0 hgh
    (fun l hl => ⟨hgi l (scalar_mul_nonzero_implies_nonzero hl), alg_hom_result l (scalar_mul_nonzero_implies_nonzero hl)⟩) h_homogeneous hfix
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence] at orbit_action
  have h_fg : fg_or_eventually (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) (m + 1 - j)) := .inl (is_fg_module_map_teichmuller_3 _ _)
  have h_fg_span_singleton : fg_or_eventually (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_majorant p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (transported_element hφ) e1
  replace e2 := congrArg (transported_element hφ) e2
  simp only [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation] at e1 e2
  rw [← transported_element, ← transported_element, ← transported_element, ← transported_element, link _ h_fg, link _ h_fg_span_singleton] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_additive_stabilizing p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [orbit_action] at e1
  refine h_val_eq_from_close p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n bound_monotone_exponent hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_additive_stabilizing p W h).2 n _ (hfix _ bound_monotone_exponent) (hfix _ hdn)
      (h_local_relation_equiv p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n normalized_valuation_ratio_core_diophantine_approximation bound_monotone_exponent hdn)
  · exact h_local_relation_equiv p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n over_k_op bound_monotone_exponent hdn

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
