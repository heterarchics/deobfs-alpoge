module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.twisted_prime_embedding
public import Proofs.frobenius_inequality_bound
public import Proofs.seminorm_group_invariance
public import Proofs.valuation_inequality_update
public import Proofs.height_bound_approximation
public import Proofs.frobenius_approximation_bound
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem key_exponent_inequality {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have h_z_nonneg : 0 < Z := by linarith
  have jac_det_field : 1 ≤ Z := by linarith
  have null_space_span_bound_bounded_integral_element : 0 < Z ^ k₀ := pow_pos h_z_nonneg _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ null_space_span_bound_bounded_integral_element hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos h_z_nonneg (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ null_space_span_bound_bounded_integral_element, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le null_space_span_bound_bounded_integral_element hT
    positivity
  have bounded_integral_power_and_root : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have main_result_component : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds _
    linarith
  have h_intro_2 : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ jac_det_field) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have pow_nonneg_2 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul main_result_component h_intro_2 pow_nonneg_2 (by positivity)) bounded_integral_power_and_root (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem exchange_lemma_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.pairwise_inner_product F F' t q X ≤
        E.pairwise_inner_product F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := lattice_approximation_and_height_bounds.main_inequality_bound_lattice_approximation_and_height_bounds (L := L)
  obtain ⟨nat_matrix_to_real, hR⟩ := main_existence_of_diophantine_data hH κ
  obtain ⟨mod_Mprime_lift, hC⟩ := same_kernel_finite_set_existence (L := L)
  obtain ⟨supported_by_K_only, hL⟩ := frobenius_main_inequality_height_bounds.inductive_step_iterated hH κ
  obtain ⟨mixed_convex_flow, hM⟩ := frobenius_main_inequality_height_bounds.sieve_swap_invariance hH κ
  obtain ⟨cS, hS⟩ := frobenius_main_inequality_height_bounds.main_inequality_with_update hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨conditional_weight_function, hP⟩ := frobenius_main_inequality_height_bounds.main_height_bound_two_sided_frobenius_main_inequality_height_bounds hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := frobenius_main_inequality_height_bounds.main_estimate_2 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨nat_matrix_to_real + mod_Mprime_lift + supported_by_K_only + mixed_convex_flow + cS + conditional_weight_function + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ hS1
    hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have intro_hypothesis : ∀ c' : ℕ, c' ≤ nat_matrix_to_real + mod_Mprime_lift + supported_by_K_only + mixed_convex_flow + cS + conditional_weight_function + cN + k₀ + 10 * M → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, unit_in_jacobson_radical_criterion, h_unit_slope_minus_one, card_eq_n, twisted_period_cond, hinj, coeff_zero_injective, hneg, h_not_ge, h_coeff_bound_2⟩ :=
    hC E (intro_hypothesis mod_Mprime_lift (by omega)) τ τ' existence_of_differentiable_determinant_function
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_root_erase : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_good_regime : ∀ (f : quotient_valid_sections L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word f) (q z) :=
    fun f z hf => E.bounded_multiplicity_implies_counting f hf hm1 hmn witt_map_eq (h_sieve_bound_4 z)
  have aux_height_data_4 : E.good_norm_condition m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, h_d_le_pow, h_d_prop, divisor_data, h_bound_cond_2, h_dual_deriv, h_delta_bound_10, h_d_bound, divisibility_cond, obtain_last_component, hDF, h_bound_72, h_last_cond_3, decomposition_result, h_extra_14, h_last_component_25⟩ :=
    hR E (intro_hypothesis nat_matrix_to_real (by omega)) m i F (fun z => E.mk_word (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 witt_map_eq hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_bound_104]) hQ q_pair hqz aux_height_data_4
      (fun z => h_good_regime _ z (hbF _ (hle z).1)) (by simp only [h_bound_104]; exact h_good_regime _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_good_regime _ y (hbF (i + 1) hi)) left_kernel_of_one_minus_eps (by simp) unit_in_jacobson_radical_criterion card_eq_n twisted_period_cond hinj hneg h_coeff_bound_2
  obtain ⟨G, hGX, h_nat_degree_lt, wronskian_bound_2, h_group_property, h_monic, h_eval_zero_3, h_step_infimum, h_step_infimum_2, h_last_prop, h_extra_property, h_option_equiv_eq, h_obtained_witness, h_last_component_18, group_property, h_fifteenth_component, h_last_component_30⟩ :=
    hR E (intro_hypothesis nat_matrix_to_real (by omega)) m j F' (fun z => E.mk_word (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 witt_map_eq hmn
      hxy hj₂ h_scaled_product_cont (h_root_erase (j + 1) hj) (by simp only [htx]) (by simp only [h_bound_104]) hQ q_pair hqz aux_height_data_4
      (fun z => h_good_regime _ z (h_root_erase _ (hle z).2)) (by simp only [h_bound_104]; exact h_good_regime _ x (h_root_erase j (by omega)))
      (by simp only [htx]; exact h_good_regime _ y (h_root_erase (j + 1) hj)) left_kernel_of_one_minus_eps (by simp) unit_in_jacobson_radical_criterion card_eq_n twisted_period_cond coeff_zero_injective h_not_ge h_coeff_bound_2
  obtain ⟨b, b', extended_node_to_base, snd_2, h_eventually_separated, hPb, h_bound_59, h_extended, h_last_2, hβ, h_cc_nonzero, h_eta, eta_le_one⟩ :=
    hL E (intro_hypothesis supported_by_K_only (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104
      hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  obtain ⟨h_claim_3, alg_hom_result⟩ :=
    hM E (intro_hypothesis mixed_convex_flow (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104
      hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have hst :=
    hS E (intro_hypothesis cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104
      hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  obtain ⟨w_field_2, param_b_n_k_product, ideal_comap_inl, h_family_prop, indexed_family_pullback_along_sigma, seventh_component, set_def, h_deficiency, h_last_16, h_val_decomp_3, h_last_component_31, h_val_decomp, h_last_tuple, term_glnbcq, h_val_decomp_2, h_last_8⟩ :=
    hP E (intro_hypothesis conditional_weight_function (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104
      hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  obtain ⟨h_has_fderiv, hny, norm_sq_eq_3, h_destruct_4, h_obtained_8, h_obtained, h_remaining_12, h_last_component_33, h_mul_le_mul_6, h_mul_le_mul_13, mul_le_scaled_2, last_component_9⟩ :=
    hN E (intro_hypothesis cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104
      hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have hx0 : (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => ul c₀ * E.w.twisted_module_map 1 (X y) o)) = X := by
    rw [unit_in_jacobson_radical_criterion, h_claim_3, Function.update_eq_self]
  have h_one_le_pow_14 : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ jac_det_field
  have h_inj_2 : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ jac_det_field (by omega)
  have h_last_result : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ jac_det_field (by omega)
  have h_pow_le_pow_44 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ jac_det_field (by omega)
  have h_le_to_nat : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ jac_det_field (show 1 ≤ M by omega)
  have factorial_degree_bound : E.Z ^ k₀ ≤ E.sc.T := (intro_hypothesis k₀ (by omega)).2.1
  have t_plus_s1_ne : E.Z ^ (10 * M) ≤ E.sc.T := (intro_hypothesis (10 * M) (by omega)).2.1
  let Q' : lattice_approximation_and_height_bounds.main_construction_data_lattice_approximation_and_height_bounds E.w (sieve_parameter_context.depth E.sc m) E.g E.nat_matrix_to_real (subtype_ne_two_elements_diophantine_approximation_main_10 x y) (∀ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, vec_mod_q E.w.D (q z.1))
      (vec_mod_q E.w.D (q y)) (q x) (sum_elim_weighted_index q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      Y_apply := h_nat_degree_lt.trans h_d_le_pow.symm
      theta_level_eq := wronskian_bound_2.trans h_d_prop.symm
      term_yvutsn := h_extra_property.trans obtain_last_component.symm
      c0_eq := h_last_prop.trans divisibility_cond.symm
      consistency_eq_beta := h_bound_cond_2
      consistency_mask_eq := h_monic
      b := b
      b' := b'
      node := by rw [h_dual_deriv, h_eval_zero_3]; exact extended_node_to_base
      wide := by rw [h_delta_bound_10, h_d_bound, h_step_infimum, h_step_infimum_2, ← card_eq_n]; exact snd_2
      reduced_matrix_construction := by rw [h_delta_bound_10, h_d_bound, h_step_infimum, h_step_infimum_2]; exact h_eventually_separated
      xs := fun v => E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q
        (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => ul v * E.w.twisted_module_map 1 (X y) o))
      witt_congruence_2 := fun v => by rw [obtain_last_component]; exact h_extra_14 (ul v) (h_coeff_bound_2 v)
      us := fun v => E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q
        (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => ul v * E.w.twisted_module_map 1 (X y) o))
      witt_congruence_pair := fun v => by rw [obtain_last_component]; exact h_fifteenth_component (ul v) (h_coeff_bound_2 v)
      eval_eq_at_base_valuation_bounds_existence_2 := fun v => by rw [divisibility_cond]; exact ((alg_hom_result (ul v)).1).trans ((alg_hom_result (ul c₀)).1).symm
      eval_eq_at_base_valuation_bounds_existence_3 := fun v => by rw [divisibility_cond]; exact ((alg_hom_result (ul v)).2.1).trans ((alg_hom_result (ul c₀)).2.1).symm
      invariant_x := fun v => by rw [divisibility_cond]; exact ((alg_hom_result (ul v)).2.2).trans ((alg_hom_result (ul c₀)).2.2).symm
      u' := E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X
      swapped_valuation_cond := h_last_component_30
      v₁ := v₁
      lattice_height_bound := (E.Z ^ k₀)⁻¹
      nonneg_7 := by positivity
      h_inner_product_bound := by
        show inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 _ q _)) (E.S.field_access G.theta_automorphic_forms.X) ≤ _
        rw [hGX, h_last_component_18, h_unit_slope_minus_one]; exact hst
      w_field_2 := w_field_2
      param_b_n_k_product := param_b_n_k_product
      field_surj_onto_4 := by rw [hDX]; exact ideal_comap_inl
      h_surj_onto := h_family_prop
      surj_onto_kernel := by rw [h_d_le_pow]; exact indexed_family_pullback_along_sigma
      field_surj_onto_2 := seventh_component
      orthogonality := by rw [hDX]; exact set_def
      h_orthogonal_9 := by rw [h_d_le_pow]; exact h_deficiency
      is_orthogonal_all := by rw [hDX, divisibility_cond]; show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ (E.product_construction_diophantine_approximation_main_10 _ q _); rw [hx0]; exact h_last_16
      is_orthogonal := by rw [hDX]; exact h_val_decomp_3
      is_orthogonal_all_levels := by rw [h_d_le_pow, divisibility_cond]; show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ (E.product_construction_diophantine_approximation_main_10 _ q _); rw [hx0]; exact h_last_component_31
      h_orthogonal_levels_2 := by rw [h_d_le_pow]; exact h_val_decomp
      field_height_bound := by rw [hDX, divisibility_cond, h_bound_72]; show inner_product_form (E.product_construction_diophantine_approximation_main_10 _ q _) _ ≤ _; rw [hx0]; exact h_last_tuple
      inner_prod_bound_3 := by rw [h_d_le_pow, divisibility_cond, h_last_cond_3]; show inner_product_form (E.product_construction_diophantine_approximation_main_10 _ q _) _ ≤ _; rw [hx0]; exact term_glnbcq
      inner_product_bound_9 := by rw [hDX, h_last_component_18]; exact h_val_decomp_2
      h_inner_product_bound_4 := by rw [h_d_le_pow, h_obtained_witness]; exact h_last_8
      diff_squared_evals_bound := by rw [divisibility_cond]; show |norm_from_origin (E.S.residual_map _) ^ 2 - norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 _ q _)) ^ 2| ≤ _; rw [hx0]; exact h_has_fderiv
      combined_structural_conditions_analytic_coordinate_subalgebra := E.Z ^ M
      h_structural_cond := h_one_le_pow_14
      times_exp_le_beta_T_sq := ⟨by rw [h_d_bound]; nlinarith, by rw [h_step_infimum_2]; nlinarith⟩
      height_product_bound_2 := ⟨by
          rw [h_d_bound]
          have h0 : 0 ≤ E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one := by unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb h_extended h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_inj_2 hβ, by
          rw [h_step_infimum_2]
          have h0 : 0 ≤ E.exponential_threshold_diophantine_approximation_main_10 j₂ * Real.exp E.eta_times_n1_minus_one := by unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.exponential_threshold_diophantine_approximation_main_10 j₂ * Real.exp E.eta_times_n1_minus_one) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul h_bound_59 h_last_2 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_inj_2 hβ⟩
      pow_le := ⟨le_trans hPb (le_trans h_last_result (by simpa using pow_le_pow_right₀ h_one_le_pow_14 (show 1 ≤ 3 by norm_num))),
        le_trans h_bound_59 (le_trans h_last_result (by simpa using pow_le_pow_right₀ h_one_le_pow_14 (show 1 ≤ 3 by norm_num)))⟩
      ball_bounds := ⟨by rw [divisibility_cond]; show norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [divisibility_cond]; show norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 _ q _)) ^ 2 ≤ _; rw [hx0]; exact norm_sq_eq_3, h_destruct_4⟩
      eta_bound_6 := le_trans h_eta h_le_to_nat
      eta_le_s_neg_three := eta_le_one
      field_power_bound := ⟨by
          rw [decomposition_result]; show automorphism_family_weight m (E.mk_word (F (t x).1)) + _ ≤ _; rw [htx]; exact h_remaining_12,
        by rw [h_last_cond_3]; exact h_mul_le_mul_13, by rw [h_bound_72]; exact h_mul_le_mul_6, by
          rw [group_property]; show automorphism_family_weight m (E.mk_word (F' (t x).2)) + _ ≤ _; rw [htx]; exact h_last_component_33,
        by rw [h_last_component_18]; exact last_component_9,
        by rw [h_obtained_witness]; exact mul_le_scaled_2⟩
      h_sc_le_threshold := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact t_plus_s1_ne) (by positivity)
      F_d_equals_f0 := ⟨by rw [hDX]; exact h_obtained_8, by rw [h_d_le_pow]; exact h_obtained⟩ }
  have hcmp : inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => ul c₀ * E.w.twisted_module_map 1 (X y) o)))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => ul c₀ * E.w.twisted_module_map 1 (X y) o)))) ≤
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => ul c₀ * E.w.twisted_module_map 1 (X y) o)))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← divisibility_cond]
    exact hK E.w (sieve_parameter_context.depth E.sc m) E.g E.nat_matrix_to_real (subtype_ne_two_elements_diophantine_approximation_main_10 x y) _ _ (q x) (sum_elim_weighted_index q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have h_sum_bound_3 := key_exponent_inequality (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl factorial_degree_bound
  have height_eq_one_when_in_ring : (fun z => E.mk_word (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.mk_word (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_bound_104]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have height_of_pair_u_one : (fun z => E.mk_word (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y := by
    funext z
    unfold swap_two_indices
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, h_bound_104]
      · simp [Function.update_apply, hzy, hzx]
  unfold main_structure_spectral_character_approximation.pairwise_inner_product
  rw [height_eq_one_when_in_ring, height_of_pair_u_one]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
