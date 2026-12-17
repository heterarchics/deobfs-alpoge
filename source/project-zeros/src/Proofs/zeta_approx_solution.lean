module

public import Proofs.iterative_zeta_inductive_data
public import Proofs.weight_sieve_construction
public import Proofs.sum_elim_scaled_assembly
public import Proofs.zeta_approximation_bundle
public import Proofs.iterative_zeta_existence
public import Proofs.asymptotic_zeta_bound
public import Proofs.chinese_remainder_lift
public import Proofs.sieve_count_bound
public import Proofs.tower_approximation_symmetry
public import Proofs.equivariance_invariants
public import Proofs.gauss_sum_transfer
public import Proofs.character_sum_smooth_bound
public import Proofs.projection_norm_inequality
public import Proofs.trunc_shift_coefficients
public import Proofs.free_lattice_independence
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer_2
import Proofs.pl_preserves_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

theorem type_sum_construction {ce c : ℕ} {Θ B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → grid_function_type} {D R o e U δ δ₁ cost_structure h_cost em : ℝ}
    (H : hypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em) :
    main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (sum_elim_scaled_pair_sieve_parity_and_spectral_tools a) (sum_elim_exp σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have blocks_eq : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.zeta_bound_2
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.transcendental_adjoin_dedekind_finite, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.n_at_least_eight, H.lattice_norm_exp_bound, H.m_leq_D_n, ?_, ?_, ?_, H.log_q_le_t, H.eta_upper_bound_3, H.log_bound_9, H.U_at_least_100⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact bijective_pairing_existence.monotone_map_inequalities.shift_preserves_property_polytope_transform_property_preservation (H.a_components_have_property α) _
    · exact bijective_pairing_existence.monotone_map_inequalities.trunc_preserves_property_polytope_transform_property_preservation (H.a_components_have_property α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.y_bound
    · exact H.y_bound.trans blocks_eq

theorem existence_of_constant_and_solution (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → grid_function_type) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em →
    filtering_conditions w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost
      em →
    Nonempty (solution_data_structure_sieve_construction_estimates w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => subtract_threshold_sieve_construction_estimates (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, grid_function_type.wt (cap_at_threshold (a α) (1 / 2)) η m 0 (log_threshold_exponent η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + zmod_equidistribution_main.sieve_decay_power sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9)
      (δ₁ + zmod_equidistribution_main.sieve_decay_power sc 9) cost_structure (C * N' * (h_cost + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, coproduct_pair_prop⟩ := main_sieve_estimate.main_transference_theorem_main_sieve_estimate hH
  obtain ⟨zeta_assembly_result, quadratic_fourier_bound⟩ := main_assembly_theorem_iterative_zeta_approximation_assembly c₀
  obtain ⟨zeta_approximation, h_in_restrict_support⟩ := iterative_zeta_existence hH c₀
  obtain ⟨h_existence_2, C, implication_chain, -, mem_adjoin_inverse_eval⟩ := sieve_main_estimate_sieve_approximation_existence c₀ 2
  refine ⟨zeta_assembly_result + zeta_approximation + h_existence_2, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := quadratic_fourier_bound ce (by omega)
  obtain ⟨c₂, left_kernel_of_one_minus_eps⟩ := h_in_restrict_support ce (by omega)
  obtain ⟨c₄, hN⟩ := mem_adjoin_inverse_eval ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ cost_structure h_cost em H s
  have matrix_step_filtration_foundations := type_sum_construction H
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hη : 0 < η := H.h_eta_pos_4
  have eta_bound : η ≤ 1 / 50 := H.eta_bound_7.trans (by norm_num)
  have hβ : (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β = h := by simp [geometric_grid_existence.geometric_grid_config]
  obtain ⟨h_omega_tends_zero, h_card_bound_14, ⟨Ω, h_main_4⟩, h_remainder_11⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (sum_elim_scaled_pair_sieve_parity_and_spectral_tools a) (sum_elim_exp σ eq eq₂) U hh hη eta_bound matrix_step_filtration_foundations
  obtain ⟨j_squared_eq_neg_one, hM1, hM2, hM3, h_growth_conditions, h_log_inverse_eq, h5, h_34, h_unit_submodule_prod⟩ := left_kernel_of_one_minus_eps _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (sum_elim_scaled_pair_sieve_parity_and_spectral_tools a) (sum_elim_exp σ eq eq₂) U matrix_step_filtration_foundations
  have hqf : sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ sum_elim_exp σ eq eq₂ α := funext (sum_elim_pow_commute eq eq₂)
  have spectral_frame : spectral_character_approximation.Frame c₀ sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)) (2 * Θ) (eq * Real.log 2) N'
      (eval_scaled_sum_elim h η a) (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact h_main_4
  let J : ∀ α, w.field_sieve_data sc (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) α) (eval_scaled_sum_elim h η a α) := fun α =>
    Sum.rec (motive := fun α => w.field_sieve_data sc (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) α) (eval_scaled_sum_elim h η a α))
      (fun β => (j_squared_eq_neg_one (Sum.inl β)).some) (fun β => (j_squared_eq_neg_one (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (sum_elim_exp σ eq eq₂ α + 2 * sc.n)
  have h_m_ge_one : ∀ α, ((sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, sum_elim_pow_commute]
    exact hM1 α
  have h_graded_approx : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.field_sieve_data sc Q (eval_scaled_sum_elim h η a α)) := by
    intro α Q _ h1 h2
    rw [sum_elim_pow_commute] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_radius : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have hypothesis_6 : ∀ i, (q' i : ℝ) * ((geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β * sc.T) ^ (2 * c₀) ≤
      sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, sum_elim_pow_commute]
    push_cast [q']
    exact h_34 (Sum.inr i)
  let ζ' : ∀ i, structure_with_cell_distance_bound w sc (q' i) (eval_scaled_sum_elim h η a (Sum.inr i)) := fun i => (h_unit_submodule_prod (Sum.inr i)).choose
  have hζ' : ∀ i (X : product_finite_type → ZMod (q' i)), uniform_random_variable X →
      |norm_from_origin ((ζ' i).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (eval_scaled_sum_elim h η a (Sum.inr i)) (eval_scaled_sum_elim h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (h_unit_submodule_prod (Sum.inr i)).choose_spec.sq_norm_eq_integral_sq X hX
  obtain ⟨h_cell_distance_bound_2, h_shifted_approx_struct, h_zeta_pow, h_range_base, box_extension_bound⟩ := s.Z_satisfies_relation
  have hν := bound_on_sieve_count ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em ν H s
  obtain ⟨⟨h_iteration_bounds, h_triple_component_3, degree_triple_data, aux_component, h_triple⟩, ⟨h_poincare, symmetric_matrix_found, h_triple_bound_3, obtain_cubic_bounds, h_obtain, h_tuple_component, product_bound_cubic, last_tuple_component⟩, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds, main_hypotheses_chain_one, h_cubic_analytic_bound, product_bound_cubic_2, h_bound_2,
    h_analytic_bound, h_pow_ne_zero_8, h_cubic_bound_16, h_main_result_9⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have h_decomp_6 := block_transform_bound (N := N') h_remainder_11 h_triple_component_3 degree_triple_data aux_component s.rat hν h_triple h_iteration_bounds
  have quadratic_form_real_part_nonnegativity := reindexed_decoding_error_bound (fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction) N' box_extension_bound
  have h_det_norm_lower_bound : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ sum_elim_exp σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.field_sieve_data sc Q ((sum_elim_scaled_pair_sieve_parity_and_spectral_tools a α).iterative_join h η)) := fun α =>
    ⟨M α, inferInstance, (h_growth_conditions α).1, (h_growth_conditions α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', corner_distance_structure (pair_to_sum_indexed (fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction) N' k)
      ((J k.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (tower_approximation_symmetry (q := 2 ^ eq₂) h_omega_tends_zero (h_log_inverse_eq (Sum.inl α)) (h_det_norm_lower_bound (Sum.inl α)) (h_shifted_approx_struct α) (J (Sum.inl α))).1
    · exact (tower_approximation_symmetry (q := 2 ^ eq) h_omega_tends_zero (h_log_inverse_eq (Sum.inr α)) (h_det_norm_lower_bound (Sum.inr α)) (h_cell_distance_bound_2 α) (J (Sum.inr α))).1
  have disjoint_not_mem := corner_distance_structure.iInf_mem_x hcf
  have hy₀ : ∀ X : product_finite_type → ∀ k : (σ ⊕ σ) × Fin N', ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) k.1), uniform_random_variable X →
      w.approximation_sequence ((lift_box_to_sum N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((lift_box_to_sum N' s.y).Y X) (w.build_mf_from_j_x N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨h_decomp_6 X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (quadratic_form_real_part_nonnegativity X hX) (disjoint_not_mem X hX)) main_hypotheses_chain_one)⟩
  have hI : isometry_on_units w.A := fun ℓ x x' hx hx' => pl_preserves_distance w.exact ℓ hx hx'
  obtain ⟨ceiling_of_N, h_n_inl, y', -, hnr, monic_root_height_bound, h_half_dim, hkp, alg_hom_result⟩ := coproduct_pair_prop w hI sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η))
    (2 * Θ) (eq * Real.log 2) h_card_bound_14 σ σ N' (eval_scaled_sum_elim h η a) (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂)) Ω spectral_frame J M h_m_ge_one hM2 h_graded_approx q'
    h_radius hypothesis_6 ζ' hζ' (lift_box_to_sum N' s.y) _ _ _ (e + 2 / sc.T) hy₀ h_poincare symmetric_matrix_found h_triple_bound_3 (by rw [hβ]; exact obtain_cubic_bounds) h_obtain h_tuple_component product_bound_cubic last_tuple_component
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_remainder_11 degree_triple (by rw [hβ]; exact square_cubic_bound) (by rw [hβ]; exact triple_product_cubic_bound)
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.m_leq_D_n
    rw [← H.n_eq] at this
    exact_mod_cast this
  have valid_encoding_all : ∀ k : σ × Fin N', (subtract_threshold_sieve_construction_estimates (a k.1) (1 / 2)).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := fun k =>
    bijective_pairing_existence.monotone_map_inequalities.shift_preserves_property_polytope_transform_property_preservation (H.a_components_have_property k.1) _
  have j_prime_eq_j : ∀ k : σ × Fin N', corner_distance_structure ((J (Sum.inl k.1)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) ((h_shifted_approx_struct k.1).toapproximation_data_field_sieve_construction) (2 / sc.T) := fun k =>
    (tower_approximation_symmetry (q := 2 ^ eq₂) h_omega_tends_zero (h_log_inverse_eq (Sum.inl k.1)) (h_det_norm_lower_bound (Sum.inl k.1)) (h_shifted_approx_struct k.1) (J (Sum.inl k.1))).2
  have h_congruence_pair : corner_distance_structure y' (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ × Fin N' => (h_shifted_approx_struct k.1).toapproximation_data_field_sieve_construction)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (corner_distance_structure.iInf_mem_x j_prime_eq_j X hX))
  have h_mul_eq_one : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun k : (σ ⊕ σ) × Fin N' => eval_scaled_sum_elim h η a k.1) (lift_box_to_sum N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [eval_scaled_sum_elim_unfold]
    exact block_transform_iterative_zeta_approximation_assembly_4 N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at monic_root_height_bound
    exact predicate_monotone_upper_predicate_height_bounds monic_root_height_bound product_bound_cubic_2 h_cubic_analytic_bound h_bound_2
  · by_cases hx : ∃ X : product_finite_type → (Box fun _ : σ × Fin N' => 2 ^ eq₂), uniform_random_variable X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (y_common_value_witness y' X hX)).trans ?_
      have e1 := norm_triangle_and_projection_bounds.triangle_inequality_norm (y'.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun k : σ × Fin N' => (h_shifted_approx_struct k.1).toapproximation_data_field_sieve_construction).Y X)
      have e2 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun k : σ × Fin N' => (h_shifted_approx_struct k.1).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        smooth_number_character_sum_bounds.character_sum_squared_bound (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => subtract_threshold_sieve_construction_estimates (a k.1) (1 / 2))
          analytic_approx hh hη eta_bound hmn valid_encoding_all (fun k => h_shifted_approx_struct k.1) (fun k => h_range_base k.1) X hX
      have bounded_rational_projection_from_linear_map : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun k : σ × Fin N' => (h_shifted_approx_struct k.1).toapproximation_data_field_sieve_construction).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have bounded_height_and_index_main_implication : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have nonzero_weight_existence_main_implication_chains_2 := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have eval_rename_sum_inr_eq_aeval_map := (h_congruence_pair X hX).trans h_pow_ne_zero_8
      calc norm_from_origin (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right implication_chain nonzero_weight_existence_main_implication_chains_2
          linarith
    · unfold y_common_value
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => h_shifted_approx_struct k.1, fun k => h_range_base k.1, fun X hX => (h_congruence_pair X hX).trans h_analytic_bound⟩
  · intro Q _ hQ hQl indexed_product_type
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have primrec_snd_unpair : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg analytic_approx)
      linarith only [u1, primrec_snd_unpair]
    have hk := lifting_approximation_sum_type (lift_box_to_sum N' s.y) h_mul_eq_one (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (h_growth_conditions (Sum.inr j)).1)
      (fun j => ⟨(h_growth_conditions (Sum.inr j)).2.1, (h_growth_conditions (Sum.inr j)).2.2.1.trans (by
        have witt_vector_generator_root_height_bounds_3_2 := Real.log_nonneg analytic_approx
        linarith only [witt_vector_generator_root_height_bounds_3_2])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) indexed_product_type
    refine le_monotone_in_delta (hkp _ _ hk) ?_
    have norm_inv_two_complex_le_one : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have pfaffian_as_determinant_of_submatrix : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.delta_nonneg_2
    have homomorphism_lift_via_surjection : δ * Real.sqrt 2 ≤ C * δ + zmod_equidistribution_main.sieve_decay_power sc 9 := by
      have ceiling_quotient_formula := mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix hδ
      have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_right implication_chain hδ
      linarith only [ceiling_quotient_formula, degree_formula_local_embedding_approximation, h_sum_bound_3]
    rw [norm_inv_two_complex_le_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right homomorphism_lift_via_surjection (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := le_from_product_indexed_bound s.upper N' ζ₁ hζ₁
    have h2 := alg_hom_result (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ₁ k).toapproximation_data_field_sieve_construction)) (box_to_int σ q₃ N') _ h1
    have hact : (shift_by_integer_map (box_to_int σ q₃ N') : (∀ k : σ × Fin N', ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = zmod_shift_add := by
      funext X d k
      simp [shift_by_integer_map, zmod_shift_add, box_to_int]
    rw [hact] at h2
    refine le_monotone_in_delta (equivariance_and_type_transport.le_congr_right_x (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ _
      rw [normed_smul_metric_space.zero_smul', entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h_sum_bound_3) (Real.sqrt_nonneg _)
  · exact monotone_predicate_height_bounds_3 (h_half_dim cost_structure (N' * h_cost) (N' * em) (block_transform_iterative_zeta_approximation_assembly_2 N' s.mod) product_bound_cubic_analytic_iteration_bounds) h_cubic_bound_16 h_main_result_9

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
