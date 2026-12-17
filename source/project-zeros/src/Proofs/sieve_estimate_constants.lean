module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.centroid_distance_iterate_norm
public import Proofs.height_scaling_bounds
public import Proofs.upper_bound_rat_estimate
public import Proofs.indicator_smul_homogeneity
public import Proofs.multivariate_growth_bound
public import Proofs.locality_smoothed_measure
public import Proofs.valuation_ordering_property

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem transformed_Y_entropy_bound (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      shift_invariance_bounds (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (sign_order_encard_bounds / (2 / 5 * h) + 2)
                              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (y_common_value S.st.y + 1) ^ 2) +
                                sc.T ^ c)
                              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        approximable_by_ball (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (sign_order_encard_bounds / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        y_common_value (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) ≤ C * Real.sqrt r * (y_common_value S.st.y + 1) ∧
        valuation_ordering_property (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, h_hom_bound⟩ := height_scaling_covering_bounds.main_covering_existence_height_scaling_covering_bounds
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hq hlq h_remaining_23 h_extra_15
    hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image hδ hU S
  have h_convolution : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_q_exists_3 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have complexification_tensor_lift : 1 ≤ Real.log q := by
    have analytic_approx : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.sc_T_lower_bound]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.sc_T_lower_bound]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_nonneg_12 : 0 ≤ y_common_value S.st.y := by
    unfold y_common_value; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_one_le_nu := rat_bound_upper_estimates.upper_bound_rat_bound_upper_estimates (by linarith) h_o_nonneg S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := multivariate_growth_bound.round_gamma_bounds C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o sign_order_encard_bounds
    (y_common_value S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.sc_T_lower_bound matrix_reduction.ge matrix_reduction.pow_le graded_ring_inst.t_pow_le_h graded_ring_inst.scale_bound matrix_reduction.hT
    (by exact_mod_cast hr1) hrM matrix_reduction.names complexification_tensor_lift hlq h_remaining_23 h_extra_15 hD0 hD1 hR1 h_o_nonneg h_eq_image h_nonneg_12 h_one_le_nu (by positivity) hch
  dsimp only at N
  obtain ⟨⟨height_bound_with_discriminant_height_and_lattice_definitions, h_height_bound_6, h_t_sq_ge_9, hTS, cast_expansion_eq, hδ1, hδ2, hwit⟩, ⟨h_partial_choice, h_witness_54⟩, ⟨exp_rho_eq, hσ1, threshold_x, h_mem_filter_2, heR, h_le_degree⟩,
      ⟨deficiency_eq_one, valuation_compat_2, term_lfbkim, elliptic_curve_identities, hc1, norm_inv_two_complex_le_one, hc3⟩, ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩, ⟨hfR, nat_degree_eq_d, hfo⟩, ⟨bilinear_form_neg_left, h_mem_filter_3, h_comp_decomp, mem_map_witness⟩⟩ := N
  have sieve_card_bound : parameter_constraints_predicate_height_bounds ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_height_bound_6, h_t_sq_ge_9, hTS, cast_expansion_eq, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := combinatorial_identities_and_iterate_bounds.iterate_boxed_property sieve_card_bound hr1 (y := S.st.y) (by linarith) hD0 h_o_nonneg h_partial_choice h_witness_54 S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_half_period_def
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have h_apply_3 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_filter_2
  have h_p_divides : ∀ v : Option ℤ, shift_invariance_bounds (spectral_character_approximation.sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := spectral_character_approximation.sieve_equidistribution.transformed_Y_entropy_bound (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') sieve_card_bound v 0 (by rw [NNReal.coe_zero, add_zero]; exact exp_rho_eq) hσ1 threshold_x h_apply_3
      (by rw [NNReal.coe_zero, add_zero]; exact heR) h_le_degree hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((spectral_character_approximation.Filter.mk_renaming_perm (spectral_character_approximation.Filter.example_values i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, spectral_character_approximation.Filter.example_values, spectral_character_approximation.Filter.mk_renaming_perm] <;> ring
  obtain ⟨h_pair_2, iterate_bound⟩ := h_hom_bound w sieve_card_bound ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact deficiency_eq_one) sign_order_encard_bounds
    (fun v => spectral_character_approximation.sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * y_common_value S.st.y) valuation_compat_2 term_lfbkim (by positivity) (fun _ => elliptic_curve_identities)
    (fun i => h_p_divides _)
    (fun i => (spectral_character_approximation.sieve_equidistribution.transform_does_not_increase_complexity (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (combinatorial_identities_and_iterate_bounds.iterate_norm_bound_combinatorial_identities_and_iterate_bounds r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact norm_inv_two_complex_le_one) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at h_pair_2
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have aeval_homogeneous_scaling_span_integrality_transcendence := predicate_smul_bound sieve_card_bound (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) pfaffian_as_determinant_of_submatrix h_unit_valuation h_pair_2
  rw [hcs] at aeval_homogeneous_scaling_span_integrality_transcendence
  have hfin := predicate_monotone_upper_predicate_height_bounds aeval_homogeneous_scaling_span_integrality_transcendence hfR nat_degree_eq_d hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show y_common_value (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0)⁻¹ (spectral_character_approximation.Filter.scaled_combination_filter ϖ sign_order_encard_bounds _)) ≤ _
    rw [indicator_smul_homogeneity.smul_linear_box_functional_squared_bounds, hcs]
    refine le_trans ?_ bilinear_form_neg_left
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_filter_3
    have hw : ∀ i : Fin 3, valuation_ordering_property (approximation_data_field_sieve_construction.smul (spectral_character_approximation.Filter.mk_renaming_perm (spectral_character_approximation.Filter.example_values i))
        (spectral_character_approximation.sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') (spectral_character_approximation.Filter.example_values i) 0 (lift_box_element r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine monotone_predicate_height_bounds_3 (smul_preserves_property_predicate_height_bounds _ (spectral_character_approximation.sieve_equidistribution.transformed_Y_spread_bound (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (spectral_character_approximation.Filter.example_values i) 0 _ hS')) ?_ (by simp)
      have h_aeval_eq_submodule : ((spectral_character_approximation.Filter.mk_renaming_perm (spectral_character_approximation.Filter.example_values i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [spectral_character_approximation.Filter.example_values, spectral_character_approximation.Filter.mk_renaming_perm] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right h_aeval_eq_submodule (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have existence_special_eigenvector : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have h_varpi_ne_zero : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := smul_preserves_property_predicate_height_bounds (10 * r : ℝ≥0)⁻¹
      (smul_preserves_property_predicate_height_bounds 3 (fiber_product_property spectral_character_approximation.Filter.fin3_embedding_injective existence_special_eigenvector (by norm_num) h_varpi_ne_zero sign_order_encard_bounds hw))
    refine monotone_predicate_height_bounds_3 hm ?_ ?_
    · rw [hcs]; push_cast; linarith [h_comp_decomp]
    · rw [hcs, hϖ]; push_cast; linarith [mem_map_witness]

end spectral_character_approximation.sieve_construction_estimates
