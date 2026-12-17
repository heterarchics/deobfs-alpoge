module
public import Proofs.galois_diophantine_approximation
public import Proofs.projection_module_properties
public import Proofs.crt_twisted_evaluation
public import Proofs.house_bound_automorphism
public import Proofs.field_sieve_parametric
public import Proofs.automorphism_vector_independence
public import Proofs.theta_element_zmod_lift
public import Proofs.galois_index_mod_p_subset
public import Proofs.asymptotic_existence_bound
public import Proofs.scaled_dist_squared_bound
public import Proofs.pi_finset_cardinality_bounds
public import Proofs.mean_rms_galois_bound
public import Proofs.norm_bound_sqrt_two_log
public import Proofs.pairwise_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.sequence_construction_and_weighted_identities

set_option maxHeartbeats 800000 in
theorem galois_number_field_property_field_galois_approximation_5 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : galois_field_diophantine_approximation_property L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ volume_real_thin_eq hq hlq quadratic_form_decomp
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.card_D_eq_finrank
  rw [← hdc] at volume_real_thin_eq quadratic_form_decomp ⊢
  set d := Fintype.card w.D with d_finrank
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.supported_by_K_only ^ 10 ≤ S := hR.2.2
  have hIn : w.monotone_predicate_le ω := hR.2.1
  have hc1 : 100 ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have moller_column_decomposition : 1 ≤ d := w.card_D_ge_one
  have tower_degree_lower_bound : (d : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hD : 0 < d := moller_column_decomposition
  have ring_hom_row_transfer_2 : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) quadratic_form_decomp
    omega
  have h_bound_plus_kappa : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_l_eq_q : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have log_height_nonneg_2 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have h_r_bound_le_qy : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast h_bound_plus_kappa
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ h_r_bound_le_qy (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := volume_real_thin_eq.choose_bounded_ideal_data with hT
  have h_approximation_5 := volume_real_thin_eq.1
  refine ⟨T.V β N', T.v_main_approximation β h_bound_plus_kappa hN2 hS1 ring_hom_row_transfer_2 hIn h_approximation_5 (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk theorem_implies etale_lifting_3 hBS hn om hom hle reduce_polynomial_identity_to_S _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.main_parametric_estimate hS hc hc1 moller_column_decomposition tower_degree_lower_bound ht hk theorem_implies (h_approximation_5 P hP).1 (h_approximation_5 P hP).2 hq' h_l_eq_q
  obtain ⟨-, ⟨one_le_h, scaled_k_pow8_eq, -, h3, -, fin_succ_lt, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast etale_lifting_3
  have he0 : 0 < e := by positivity
  have h_component_weight_3 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : hypothesis_bundle_sequence_construction_and_weighted_identities t ((k : ℝ) * t) e S k i₀ n om :=
    { good_state_pos := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      log_sum_expansion := rfl
      chain_edge_lengths_positive := he0
      degree_bound_under_map_over_morphism := h_component_weight_3
      h_threshold_2 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      iterative_join := hom
      product_bound_approximation_growth_bounds := hle
      h_om_monotone := reduce_polynomial_identity_to_S }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_approximation_5 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.scaled_count Y N' := by
    unfold main_construction_data_additive_combinatorics_sieve.scaled_count
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n),
      proper_analytic_action_data (pair_height_add (E 0) (E 1)) ∧ w.valid_modular_assignment P n (delta_i S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I)],
        Nonempty (field_data.main_hypothesis_structure_distance_bound_and_measure_construction (w.sys P (h7 P hP)) n (E 0) (T.scaled_lift_zmod P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.bounded_finset_field_sieve_construction Y N') (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I) (T.def_complement_subset_mod_p β P n (w.floor_scaled_power_field_sieve_construction Y S) k)
          (w.lipschitz_selection_map β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (w.false_paired_element_from_galois β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (T.def_pair_with_shifted_element β P (H' := w.floor_scaled_power_field_sieve_construction Y S))
          (T.fiber_set_bounded_dependence_structure P n) (T.OpSubgroupStructure β N') (entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k) (1 / k) (S⁻¹ ^ 30) S (w.log_weighted_bound_field_sieve_construction S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.normalized_cardinality_ratio Y S) (1 / (w.floor_scaled_power_field_sieve_construction Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, main_hypothesis_bundle_instance, k_at_least_three, h_log_deriv_2, -, nonvanishing_log_representation⟩, ⟨height_ge_one, -, h_reindex, h_g3_fixed, h_sum_bound_24, -, hζ'⟩, -,
      ⟨h_prime_contains, hQ, -, h_tau_le_pow, h_tau_in_s, -, e_le_tau_pow, -⟩, ⟨h_nonneg_22, h_sum_log_bound, hδ1, -⟩, ⟨norm_nonneg_z, coordinate_satisfies_H⟩, -⟩ := num P hP
    have evals_vanish := (h_approximation_5 P hP).1
    have mul_height_bound : (P : ℕ) ≤ 2 * Y := by
      have h1 := (h_approximation_5 P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have log_height_nonneg_2 : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, trunc_error_bound_2, -, h_coord_pair⟩ := T.v_mod_p_reduction β h_bound_plus_kappa hN2 (hIn hP) evals_vanish h_prime_contains
    have h_transfer_witness : proper_analytic_action_data (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact pairwise_independent_iff.2 trunc_error_bound_2
    have h_e_eq_zero : w.valid_modular_assignment P n (entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime P n N') E (T.V β N') :=
      ⟨h_transfer_witness, fun α => by unfold entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime; exact_mod_cast h_coord_pair α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have exists_good_approximation := T.galois_approximation_extension_crt_twisted_module_construction β hIn hP hn1 h_e_eq_zero
    have hτ1 : w.error_bound_expression_field_sieve_construction S P n Y N' ≤ 1 :=
      e_le_tau_pow.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have h_red : Real.sqrt (2 * Real.log ((Y : ℝ) * w.scaled_count Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) nonvanishing_log_representation
    have hL := T.main_construction_under_bounds β (k := k) hIn hP hn1 h_bound_plus_kappa hN2 evals_vanish mul_height_bound hQ hS hc hc1 tower_degree_lower_bound hζ' h_e_eq_zero hτ1 height_ge_one h_g3_fixed h_sum_bound_24
      (by omega) h_red
    obtain ⟨hcard, -⟩ := T.complement_avoids_image β P n (w.floor_scaled_power_field_sieve_construction Y S) k (by omega)
    have h_obtain_9 : p_adic_norm_formula (gamma_condition (w.core P).W' (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N'))) + 1 ≤ S := by
      have h1 := (norm_bound_sqrt_two_log_YN (w.core P).W' h_bound_plus_kappa hM2).1
      change p_adic_norm_formula (gamma_condition (w.core P).W' (coordinate_projection_probabilistic_independence_bounds (additive_combinatorics_sieve.three_element_test_set Y (w.scaled_count Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) nonvanishing_log_representation
    refine ⟨E, trunc_error_bound_2, ⟨h_transfer_witness, fun α => (h_e_eq_zero.2 α).trans h_tau_in_s⟩, ?_⟩
    exact field_data.main_asymptotic_existence_distance_bound_and_measure_construction (w.sys P (h7 P hP)) w.implies_cohomological_bound_hypotheses_3 hyps (pairwise_independent_iff.1 exists_good_approximation.1)
      (fun i => T.depends_on_set β h_bound_plus_kappa hN2 i) exists_good_approximation hL hcard hS1 hnS hnp h_obtain_9 main_hypothesis_bundle_instance (coordinate_satisfies_H.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) norm_nonneg_z k_at_least_three h_log_deriv_2 h_tau_le_pow h_nonneg_22 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) h_sum_log_bound hδ1
      (by positivity)
  choose E trunc_error_bound_2 morphism_point hI using hex
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I)],
        Nonempty (field_data.main_hypothesis_structure_distance_bound_and_measure_construction (w.sys P (h7 P hP)) n (E P hP 0) (T.scaled_lift_zmod P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.bounded_finset_field_sieve_construction Y N') (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I) (T.def_complement_subset_mod_p β P n (w.floor_scaled_power_field_sieve_construction Y S) k)
          (w.lipschitz_selection_map β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (w.false_paired_element_from_galois β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (T.def_pair_with_shifted_element β P (H' := w.floor_scaled_power_field_sieve_construction Y S))
          (T.fiber_set_bounded_dependence_structure P n) (T.OpSubgroupStructure β N') (entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k) (1 / k) (S⁻¹ ^ 30) S (w.log_weighted_bound_field_sieve_construction S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.normalized_cardinality_ratio Y S) (1 / (w.floor_scaled_power_field_sieve_construction Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, h_ideal_power_bound⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  haveI : Finite (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I) := Lift.lift_finite_index_set _ _
  letI : Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have h_coeff_bound_2 := T.house_bound_under_parameters β hc1 tower_degree_lower_bound hζ hS h3 fin_succ_lt
  have chi_exists := T.nonvanishing_under_parameters β hc1 tower_degree_lower_bound hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) × Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) I, inferInstance,
    ⟨w.pair_with_false_and_unit scaled_k_pow8_eq⟩, T.construct_lattice_instance_crt_twisted_module_construction β N' t (1 / 2 + e.toNNReal) h_bound_plus_kappa hN2 hD scaled_k_pow8_eq hθ hθ₁ h_coeff_bound_2 chi_exists, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_ideal_power_bound P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨h_sqrt_bound_5, h_param_bound⟩⟩ := num P hP
  have hs := mean_rms_galois_bound.galois_module_distribution_bound T β (h7 P hP) hIn hP hn1 (trunc_error_bound_2 P hP) F h_bound_plus_kappa hN2 hD scaled_k_pow8_eq hθ hθ₁ h_coeff_bound_2 chi_exists
    h_sqrt_bound_5 h_param_bound hS1
  exact ⟨hs.1, E P hP, morphism_point P hP, hs.2⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
