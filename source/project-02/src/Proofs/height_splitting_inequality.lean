module
public import Proofs.polynomial_height_bounds_2
public import Proofs.polynomial_homogenization_2
public import Proofs.tower_growth_inequalities
public import Proofs.poly_coeff_natabs_log_height
public import Proofs.g_bounded_iterate_growth
public import Proofs.aeval_nonzero_height_chain

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.homogenization_height_bounds
open NumberField Height Module MvPolynomial derivations_and_power_series_independence bounded_height_framework.V.algebraic_independence_bounding

theorem eval_polynomial_family {g r e n g₂ Gg is_valid_config A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + is_valid_config) ≤ B) {hz hs span_2 L coefficient_true_branch subspace_family_trivial h_weights eta_to_fourth : ℝ}
    (norm_nonneg_z : 0 ≤ hz) (hbc : 0 ≤ span_2) (hL : 1 ≤ L) (h_log_height_bound_3 : coefficient_true_branch ≤ d * Gg) (h_coefficient_nonneg : 0 ≤ coefficient_true_branch) (h_mul_le_19 : subspace_family_trivial ≤ span_2)
    (h_sum_split_2 : h_weights ≤ n * subspace_family_trivial + (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L))
    (hS : eta_to_fourth ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L))
    (hsplit : e * hz - hs ≤ h_weights + eta_to_fourth) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * span_2 + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have h_coeff_eq_15 : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have h_g3_fixed : ((g : ℝ) + 1) * (n * Gg * d + is_valid_config) ≤ B := by exact_mod_cast h3
  have l_pos : (0 : ℝ) ≤ L := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_special_ne_zero : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) norm_nonneg_z) (mul_nonneg quadratic_form_real_part_nonnegativity (add_nonneg hbc h_coefficient_nonneg)))
      (mul_nonneg (Nat.cast_nonneg _) l_pos)
  have f2 : (n : ℝ) * subspace_family_trivial ≤ n * span_2 := mul_le_mul_of_nonneg_left h_mul_le_19 quadratic_form_real_part_nonnegativity
  have parametric_hypotheses_imply_cardinality_bound : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L) := mul_le_mul_of_nonneg_right hR h_special_ne_zero
  have pair_five_eq_ex : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ norm_nonneg_z
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have G_property_6 : ((g : ℝ) + 2) * n * span_2 ≤ A * span_2 := mul_le_mul_of_nonneg_right h2' hbc
  have unit_shift_lemma : coefficient_true_branch ≤ d * Gg * L := h_log_height_bound_3.trans (le_mul_of_one_le_right (by positivity) hL)
  have h_coefficient_bound_2 : ((g : ℝ) + 1) * n * coefficient_true_branch ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left unit_shift_lemma (mul_nonneg hg1.le quadratic_form_real_part_nonnegativity)
  have h_mul_bound_3 : ((g : ℝ) + 1) * (n * Gg * d + is_valid_config) * L ≤ B * L := mul_le_mul_of_nonneg_right h_g3_fixed l_pos
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * span_2 + (g + 1) * n * coefficient_true_branch + (g + 1) * is_valid_config * L := by ring
  have eval_one_neg_three_sum_twelve : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (span_2 + coefficient_true_branch) + is_valid_config * L) := by
    ring
  have eval_one_plus_three_sum_twelve : ((g : ℝ) + 2) * n * span_2 = n * span_2 + (g + 1) * n * span_2 := by ring
  have eval_zero_neg_poly_eq_t_minus_three_sq : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * is_valid_config * L = (g + 1) * (n * Gg * d + is_valid_config) * L := by ring
  rw [e1]
  linarith

theorem transfer_property_between_sequences_homogenization_height_bounds_2 {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hT : hypotheses G) (h_hypothesis_2 : valuation_extension_existence_derivation_height_main G)
    (h_weighted_homog_sum : main_existence_property_derivation_height_main G) (h_homogeneous_sum_bound : homogeneous_sum_bound G) (h_context : sup_log_sum_bound G)
    (h_height_bound_10 : height_bound_with_group_statement G (shifted_bound_function_algebraic_independence_bounding G)) : multi_poly_height_bound G' (shifted_bound_function_algebraic_independence_bounding G') := by
  intro g k _ _ θ r ι _ ρ hρ ω grothendieck_group homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_condition_5 K _ _ o ξ hg q_exists ι' _ σ e hσ hcard bounded_dependence_14 h_complement_codiscrete hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h_bounded_4 : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hlt : ∀ b, b < G b := (growth_hierarchy_axioms_holds G h_bounded_4).1
  obtain ⟨hb1, hb2, h_growth_bound_19, -, w_lower_bound, h_last_component_23, growth_bound, h_scaled_degree_bound, h_growth_bound_12, h_growth_bound_11, -, -⟩ := height_one_set left_kernel_of_one_minus_eps g 0
  have place_log_norm_eq : r + 1 ≤ g := h_condition_5.2.2.2.1
  have h_witness_56 : Fintype.card ι ≤ g := h_condition_5.2.2.1
  have h_inr_eq_one : ξ o = 1 := hg.1.2.1
  have eval_one_plus_three_sum_twelve : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have eval_zero_neg_poly_eq_t_minus_three_sq : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_weight_4 : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have analytic_zeta_polynomial_dependence_result : g + 1 ≤ G^[4] g := w_lower_bound
  have galois_factor_multiplicative : g ≤ G^[3] g := hb1.trans hb2
  have auxiliary_lie_divisor_coefficient_bound : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [h_weight_4] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_growth_bound_11)
  obtain ⟨Φ, T, hΦ₁⟩ := h_weighted_homog_sum g k θ r ι ρ hρ ω grothendieck_group homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_condition_5 K o ξ hg
  have hΦ : Φ.setup_satisfies_conditions (G^[3] g) (fun _ : Unit => θ) ∅ T := relation_monotone_in_degree_degree_monotonicity_and_splitting hΦ₁ hb2
  set y := vars_avoiding_subgroup (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' h_sigma_prop_3 hσ' using bounded_dependence_14
  have h_sigma_2 : ∀ i, integer_lift_property (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := implies_homogenization_height_bounds ⟨σ' i, h_sigma_prop_3 i, hσ' i⟩
    exact ⟨p, poly_degree_monotone_algebraic_independence_bounding galois_factor_multiplicative hp, he⟩
  obtain ⟨i₀, hi₀⟩ := valuations_heights.exists_nonvanishing_aeval ω hno h_inr_eq_one
  have he : e ≤ g := by
    have kernel_nonzero : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree kernel_nonzero, ← hσ' i₀]
    exact (eval_coeff_total_degree_bound θ _).trans (h_sigma_prop_3 i₀).1
  have finrank_eq_card_x : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, height_bound_with_discriminant_height_and_lattice_definitions, existence_special_eigenvector⟩ := chart_hom_existence h_hypothesis_2 h_condition_5.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) finrank_eq_card_x (by omega)
    (evaluation_divisibility_monotone (by omega) (algebraic_element_satisfies h_condition_5.2.1 y))
    (fun l => evaluation_divisibility_monotone h_growth_bound_19 (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, h_second_component_24, h_eval_preservation, h_witness_31⟩ := homogeneous_lift_with_evaluation_preservation o h hh
  rw [eval_zero_neg_poly_eq_t_minus_three_sq] at h_second_component_24
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have h_bounded_height_iter : bounded_height_number_field_structure (G^[6] g) q' :=
    poly_degree_monotone_algebraic_independence_bounding growth_bound (valuation_mul_ball_containment_transcendence (degree_of_variable (some o)) h_second_component_24)
  set q : MvPolynomial (Fin (r + 1)) k := eval_poly_ring_hom θ q' with hq_def
  have h_approx_4 : q = X o * eval_poly_ring_hom θ H := by
    simp only [hq_def, hq', eval_poly_ring_hom, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [h_approx_4]
    exact (isHomogeneous_X k o).mul (h_eval_preservation k θ)
  have h_aeval_eq_q : aeval ξ q ≠ 0 := by
    rw [h_approx_4, map_mul, aeval_X, h_inr_eq_one, one_mul, aeval_option_map, h_witness_31 K _ ξ h_inr_eq_one]
    exact height_bound_with_discriminant_height_and_lattice_definitions
  have hcos := h_height_bound_10 (G^[6] g) k θ r ι Unit ρ hρ ω grothendieck_group homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (number_field_degree_bound_monotone h_condition_5 (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', h_bounded_height_iter, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', poly_degree_monotone_algebraic_independence_bounding auxiliary_lie_divisor_coefficient_bound h_bounded_height_iter, rfl⟩, hqhom, h_aeval_eq_q, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_lift_growth, growth_bound_result⟩ := height_one_set left_kernel_of_one_minus_eps g (finrank ℚ F)
  have hbc := ω.height_nonneg_derivation_height_main z
  have hL := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have h_diff_3 := logHeight_nonneg z
  have log_height_nonneg_2 := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.is_pull_family fun _ : Unit => q := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold shifted_bound_function_algebraic_independence_bounding at h' ⊢
      rw [h_weight_4] at h'
      have ceiling_quotient_formula : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.restricted_log_height_good_points_derivations z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' h_diff_3 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_growth_bound_11
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast growth_bound_result
      push_cast at c1 c2
      have degree_formula_local_embedding_approximation : (g : ℝ) * (G^[7] g * ω.restricted_log_height_good_points_derivations z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.restricted_log_height_good_points_derivations z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have unit_shift_lemma : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) h_diff_3
      nlinarith
  · right
    have h_cross_block : z o ≠ 0 := fun h0 => hqz (by rw [h_approx_4]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_cross_block
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact valuations_heights.normalized_zero_of_nonzero_coord ω hρ hg z hzρ h_cross_block
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, valuations_heights.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_cross_block)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← h_witness_31 F _ x hxo, ← aeval_option_map]
      intro h0
      exact hxq (by rw [h_approx_4, map_mul, h0, mul_zero])
    obtain ⟨shifted_embedding_plus, hD, aeval_eq_theta, h_compose_elim⟩ := existence_special_eigenvector F x hspec hxh
    have hD' : has_basis_decomposition (G (G^[3] g)) y shifted_embedding_plus := by rw [eval_one_plus_three_sum_twelve]; exact hD
    have hmem : ∀ a, bounded_dependence_with_constant (G^[4] g) y a → a ∈ shifted_embedding_plus.A := fun a ha => (hD a ha).1
    have theta_le_ssup : algebraMap k K θ ∈ shifted_embedding_plus.A := hmem _ (evaluation_divisibility_monotone (by omega) (algebraic_element_satisfies h_condition_5.2.1 y))
    have h_in_or_inv : ∀ l, ξ l ∈ shifted_embedding_plus.A := fun l => hmem _ (evaluation_divisibility_monotone h_growth_bound_19 (hΦ.2.2.2.2.2.2 l).1)
    have shifted_eval_eq : ∀ i, shifted_embedding_plus.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (cone_val_aeval_preservation shifted_embedding_plus theta_le_ssup aeval_eq_theta ξ h_in_or_inv (σ' i)).2]
      exact congrArg (fun f => aeval f (eval_poly_ring_hom θ (σ' i))) (funext h_compose_elim)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, integer_lift_property g (fun _ : Unit => θ) p →
        bounded_dependence_with_constant (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      special_inverse_set.degree_bound_aeval_2 hT h_bounded_4 hΦ₁ hb (mono_degree_homogenization_height_bounds_3 hb1 hp)
    have h_aeval_ne_zero_8 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [h_inr_eq_one]; exact one_ne_zero) _ (implies_homogenization_height_bounds ⟨σ' i₀, h_sigma_prop_3 i₀, hσ' i₀⟩)
      have neg_varpi_le_xi : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [h_inr_eq_one, div_one]
      rw [neg_varpi_le_xi] at hs
      rw [← shifted_eval_eq]
      exact (hD _ (evaluation_divisibility_monotone h_growth_bound_19 hs)).2 hi₀
    have eventually_near_zero_2 : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ shifted_embedding_plus.A ∧ shifted_embedding_plus.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have tail_in_ball : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨tail_in_ball, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ shifted_embedding_plus.A := hmem _ (by rw [← eval_one_plus_three_sum_twelve]; exact special_inverse_set.ratio_algebraically_independent hT hΦ tail_in_ball l)
      refine ⟨hA, ?_⟩
      have hm := valuations_heights.valuation_val_mul shifted_embedding_plus hA (h_in_or_inv b)
      rw [div_mul_cancel₀ _ tail_in_ball, h_compose_elim, h_compose_elim] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have h_val_eq : ∀ b, x b ≠ 0 → ∀ i, shifted_embedding_plus.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := eventually_near_zero_2 b hxb
      rw [← hσ' i, (cone_val_aeval_preservation shifted_embedding_plus theta_le_ssup aeval_eq_theta _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (eval_poly_ring_hom θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, option_indexed_sequence, hT₀, hS, hsplit⟩ := valuations_heights.existence_bounded_place_set ω σ hσ x hxo i₀ h_aeval_ne_zero_8
    have h_sum_split_2 := h_homogeneous_sum_bound (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ q_exists ι' σ e hσ (hcard.trans galois_factor_multiplicative) h_sigma_2
      hno F shifted_embedding_plus hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_cross_block)
    have h_log_height_eq : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, valuations_heights.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_cross_block))
    have h_comap_ideal_2 : ω.restricted_log_height_good_points_derivations x = ω.restricted_log_height_good_points_derivations z := by
      rw [hxs]
      exact valuations_heights.number_field_valuation_smul_invariant ω z (inv_ne_zero h_cross_block)
    have continuous_on_ball : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.restricted_log_height_good_points_derivations z := by
      have h := schmidt_bunnell_jacobian.restricted_sum_le_omega ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← h_comap_ideal_2]
      exact e1.symm.le.trans (by convert h)
    simp only [normalized_sum_split_places, gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main, h_compose_elim, shifted_eval_eq, aeval_eq_theta, eval_one_plus_three_sum_twelve, Fintype.sum_unique] at h_sum_split_2
    rw [hhx, h_comap_ideal_2] at h_sum_split_2
    rw [hhx, h_log_height_eq] at hsplit
    set term_index_type : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have h_nonvanishing_14 : ∀ w ∈ S, option_indexed_sequence w ∈ term_index_type := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set existence_of_special_element_F : ℝ := ω.auxiliary_height_bound_derivation_height_main G (G^[3] g) (fun _ : Unit => shifted_embedding_plus.val (algebraMap k K θ)) fun l => shifted_embedding_plus.val (ξ l) with h_e_le_t
    have hint : ∀ b ∈ term_index_type, ∑ w ∈ S.filter (fun w => option_indexed_sequence w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (option_indexed_sequence w)) (σ i))) ≤ existence_of_special_element_F := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨tail_in_ball, hc⟩ := eventually_near_zero_2 b hxb
      have hI := h_context (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ tail_in_ball ι' σ (hcard.trans galois_factor_multiplicative)
        (fun i => hsize b tail_in_ball _ (implies_homogenization_height_bounds ⟨σ' i, h_sigma_prop_3 i, hσ' i⟩))
        (valuations_heights.trdeg_lower_bound_with_specialization ω hρ hg.1 Φ h_complement_codiscrete hΛ tail_in_ball) F shifted_embedding_plus hD' (S.filter fun w => option_indexed_sequence w = b)
        (fun w hw l => by
          obtain ⟨w_in_s, h_aeval_eq_submodule⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← h_aeval_eq_submodule]
          exact (hS w w_in_s).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [h_val_eq b hxb]
    have h_finite_support_7 : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (option_indexed_sequence w)) (σ i))) ≤ (r + 1) * existence_of_special_element_F := by
      rw [← Finset.sum_fiberwise_of_maps_to h_nonvanishing_14]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h_special_ne_zero : 0 ≤ existence_of_special_element_F := by
        have a1 := logHeight_nonneg (fun l => shifted_embedding_plus.val (ξ l))
        have a2 := ω.height_nonneg_derivation_height_main (fun l => shifted_embedding_plus.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (shifted_embedding_plus.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
        simp only [h_e_le_t, gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have card_lt_bound : (term_index_type.card : ℝ) ≤ r + 1 := by
        have : term_index_type.card ≤ r + 1 := (Finset.card_le_univ term_index_type).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right card_lt_bound h_special_ne_zero
    have h_special_elem : existence_of_special_element_F = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.restricted_log_height_good_points_derivations z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [h_e_le_t, gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main, h_compose_elim, aeval_eq_theta, eval_one_plus_three_sum_twelve, Fintype.sum_unique]
      rw [hhx, h_comap_ideal_2]
    rw [h_special_elem] at h_finite_support_7
    exact eval_polynomial_family (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (is_valid_config := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F)) (d := finrank ℚ F) place_log_norm_eq h_last_component_23 h_growth_bound_12 (by unfold shifted_bound_function_algebraic_independence_bounding; exact h_lift_growth) h_diff_3 hbc hL
      (log_height_solution_bound hT h_condition_5.2.1 F) (zero_le_logHeight₁ _) continuous_on_ball h_sum_split_2 h_finite_support_7 hsplit

end valuation_height_bounds_3.derivation_height_main.homogenization_height_bounds
