import Proofs.surjectivity_global_condition
import Proofs.bounded_field_degree_2
import Proofs.bounded_power_coset_transfer
import Proofs.jet_extension_scaling
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
theorem main_result_divisibility_relation_filtration (leaf_2 : loc_global_hypotheses) (twisted_eval_hom : p_henselian_ring_conditions) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (el : formal_etale_algebraic_uniqueness) (eps : etale_standard_property) (typeclass_composition : lift_consistency_property) (existence_lift_and_compatibility_witt_vector_factorization : existence_and_uniqueness_of_lifts) (nb : proposition_param_7) (span : proposition_param_6) (inc : jacobson_lift_property)
    (trivial_implication_2 : submonoid_characterization) (e0_closure_and_membership_under_global_hypotheses : step19_E0_multiplicative_closure) (main_theorem_26 : step20_eigenvector_existence) (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property) (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) : step21_universal_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 inc)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 trivial_implication_2) <| inductive_step_combine_two e0_closure_and_membership_under_global_hypotheses <| inductive_step_combine_two main_theorem_26 <| inductive_step_combine_two (tale_main_theorem ⟨leaf_2, twisted_eval_hom, shift_odd_indexed_linear_map, el, eps, typeclass_composition, existence_lift_and_compatibility_witt_vector_factorization, nb, span⟩) <|
    base_case_30_times_one fun D _ p _ e _ h3 _ κ _ main_theorem_26 _ e0_closure_and_membership_under_global_hypotheses _ trivial_implication_2 _ inc k E₀ r M countable_mv_polynomial a ha U φ I p_lifts_to_ring n g m f v => by
  obtain ⟨c1, c2, -⟩ := e0_closure_and_membership_under_global_hypotheses k E₀ r
  have hs : ∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, g ∈ lattice_reindexing_linear_maps e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | kappa_injective
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (trivial_implication_2 k ⟨⟨lattice_reindexing_linear_maps e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.sigma_on_W.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (main_theorem_26 k E₀ kappa_injective r)).ge m
  let J : level_k_data e k := ⟨M, countable_mv_polynomial, a, ha, U, φ, I, p_lifts_to_ring, n⟩
  refine κ.jet_universe_contains_special_set r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.scaling_factor_existence r (from_automorphic_torus_weight al) on
  have P := κ.p_in_weight_set.2.1
  have i : henselian_generic_fiber_condition e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights e.H ℂ := e.hH.1.h_mu_property le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.eigenvalue_conjugation_relation trace_norm_lt_one_implies_x_small e (B.mem_submonoid_iff_complex_unit.1 (B.membership_via_norm_power h3 ideal_map_preservation matrix_block_embedding (alpha_construction_in_target_set h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← map_preserves_one_p_adic_valuation_galois_2]
        exact equiv_of_eqv e.eq_on_X_from_aeq.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.minimum_exponential_sum_implies_zero_derivative (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.property_downward _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.G_has_inverses m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.G_has_inverses m₁
    have : matrix_to_complex e ε * g₁ = t * h₀ := matrix_congruence_left_cancellation on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change matrix_to_complex e ε ∈ _
    rw [← mul_one (matrix_to_complex e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (algebraic_group_decomposition.torus_in_group_G ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.jet_extension_exists J
  obtain ⟨y, ⟨one_le_y_x, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.p_lifts_to_ring b i a2 diagonal_at_level_k d1
  obtain ⟨x, ⟨x1, c0_prime_bound⟩, -⟩ := t.un _ _ z G _ _ P κ.p_lifts_to_ring b (ring_hom_image_preserves I.fr.1 z) (quotient_ker_map_first I.fr.2.1 z) (level_k_map_ring_hom z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.p_in_weight_set.2.2.1.isPrime (one_le_y_x.trans x1.symm)
  rw [← t.hm.1.pair_element, one_le_y_x, show z.comp J.U.j = _ from s] at c
  refine κ.mem_open_map_mul (J := J) r m (hs _ (map_mul_int_to_complex (inverse_g_in_set κ.h_mu_property m) m')) ⟨s, α, E, ε, from_automorphic_torus_weight al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (bounded_det_F (g_satisfies_condition_H κ.h_mu_property m))]
  exact equiv_trans_divisibility_relation_filtration (equiv_symm_divisibility_relation_filtration c0_prime_bound) (equiv_trans_divisibility_relation_filtration c (equiv_mul_left_x g' y2)))
end almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
