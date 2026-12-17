module
public import Proofs.bounded_model_framework
public import Proofs.combinatorial_fintype_bound
public import Proofs.rational_point_cover
public import Proofs.mv_poly_coeff_bounded

@[expose] public section

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.matrix_construction_exists

def two_g_sq_plus_one (g : ℕ) : ℕ := 2 * g * g + 1
def g_times_expansion (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * two_g_sq_plus_one g) + 1)
def apply_to_g (orthogonal_complement_factorization : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := orthogonal_complement_factorization (g * g) ((g_times_expansion g + two_g_sq_plus_one g) * g)
def def_total_weight (g : ℕ) : ℕ := product_formula_nktheta g g (two_g_sq_plus_one g) (g_times_expansion g) + squared_k_product_formula g g (two_g_sq_plus_one g) (g_times_expansion g)
def composite_bound_kappa_g (κ g : ℕ) : ℕ := expanded_product_formula g g (two_g_sq_plus_one g) (g_times_expansion g) + double_k_product_formula g g (two_g_sq_plus_one g) (g_times_expansion g) +
  linear_theta_k_formula g g (two_g_sq_plus_one g) (g_times_expansion g) + g * def_total_weight g + κ
def helper_bound_kappa_g_m (κ g m : ℕ) : ℕ :=
  dimension_formula_filtered_submodule_main_theorem g κ (def_total_weight g) (composite_bound_kappa_g κ g) (m + 1) (factorial_plus_M ((κ + 1) ^ g)) (g_times_expansion g) +
    param_M_m_formula ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def scaled_bound_bounded_model_framework_3 (orthogonal_complement_factorization : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * helper_bound_kappa_g_m (apply_to_g orthogonal_complement_factorization g) g m ^ 2

theorem loc_degree_bound_monotone {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : height_bound_algebraic_independence k Q' J F) : height_bound_algebraic_independence k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (bounded_poly_construction_existence.valuation_nonneg_witt_vector_weight_filtration _)).trans (h.2 a)⟩

theorem main_growth_bound_theorem_bounded_model_framework_3 (hRE : polynomial_substitution_evaluation) (h_weighted_bound_3 : height_bound_with_linear_map) (sl_condition : main_approximation_lemma_witt_vector_filtration_and_weighted_graded_2) (hSC : derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_2)
    (h_conjugation : homogeneous_polynomial_existence_witt_vector_filtration_and_weighted_graded) (degree_upper_bound : frobenius_ghost_witt_identities) (hT : derivation_height_bounds) (hSM : shifted_basis_existence_property) (h3 : null_membership_proposition) (h_intro_var_22 : frobenius_coefficient_properties)
    (h_growth_conditions : diophantine_approximation_existence_filtered_submodule_main_theorem) (auxiliary_inequality_main_result : eval_bound_degree_k) {orthogonal_complement_factorization : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → hilbert_property_bound S N (orthogonal_complement_factorization S' N')) : polynomial_bound_with_size (apply_to_g orthogonal_complement_factorization) (scaled_bound_bounded_model_framework_3 orthogonal_complement_factorization) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have term_neg_x : n ≤ g := by omega
  have bilinear_form_g_invariance : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have linear_step_bound : linear_step_formula (Fintype.card σ) n ≤ two_g_sq_plus_one g := by
    have : n - 1 ≤ g := by omega
    unfold linear_step_formula two_g_sq_plus_one
    gcongr
  generalize hθ : linear_step_formula (Fintype.card σ) n = θ at linear_step_bound
  have component_x : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ g_times_expansion g := by
    unfold g_times_expansion
    gcongr
  have hA := existence_of_specialized_cover hRE h_weighted_bound_3 sl_condition hSC h_conjugation degree_upper_bound hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (apply_to_g orthogonal_complement_factorization g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [scaled_bound_bounded_model_framework_3]
  generalize apply_to_g orthogonal_complement_factorization g = κ at hA ⊢
  have := bounded_degree_polynomials_finite_bounded_degree_polynomial_finiteness_4 σ κ
  let : Fintype (homogeneous_exponent_type σ κ) := Fintype.ofFinite _
  have integer_matrix_to_complex : Fintype.card (homogeneous_exponent_type σ κ) ≤ (κ + 1) ^ g := (bounded_degree_polynomials_card_bound_bounded_degree_polynomial_finiteness_4 σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have mul_le_mul_2 := Nat.mul_le_mul integer_matrix_to_complex integer_matrix_to_complex
  have cM' := integer_matrix_to_complex.trans (Nat.le_mul_self _)
  have h_sym_transfer := Nat.mul_le_mul bilinear_form_g_invariance (by omega : Fintype.card α ≤ g)
  obtain ⟨W_c1_eq_M1_c, h_det_ne_zero_4⟩ : ∃ W_c1_eq_M1_c, W_c1_eq_M1_c = helper_bound_kappa_g_m κ g m := ⟨_, rfl⟩
  rw [← h_det_ne_zero_4]
  rw [helper_bound_kappa_g_m] at h_det_ne_zero_4
  have sq : 2 * W_c1_eq_M1_c ≤ 4 * W_c1_eq_M1_c ^ 2 := by nlinarith
  have hC := hB (bounded_nilpotent_factorization_data α β σ κ) (numerator_index_type_filtered_submodule_main_theorem β σ κ) (Option φ) n 3 (4 * W_c1_eq_M1_c ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := nullstellensatz_transfer_conditional hT h3 h_intro_var_22 h_growth_conditions auxiliary_inequality_main_result α β σ φ n k _ κ _ _ (m + 1) _ _ W_c1_eq_M1_c _ _ hn hk m.succ_pos hA
    (combinatorial_bound_with_fintype hSM σ κ (m + 1) k _ m.succ_pos integer_matrix_to_complex) (implies_core_condition (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at component_x
      have eg : product_formula_nktheta n k θ a + squared_k_product_formula n k θ a ≤ def_total_weight g := by
        unfold def_total_weight product_formula_nktheta squared_k_product_formula
        gcongr
      generalize product_formula_nktheta n k θ a + squared_k_product_formula n k θ a = E at eg
      have dg : expanded_product_formula n k θ a + double_k_product_formula n k θ a + linear_theta_k_formula n k θ a + k * E + κ ≤ composite_bound_kappa_g κ g := by
        unfold composite_bound_kappa_g expanded_product_formula double_k_product_formula linear_theta_k_formula
        gcongr
      refine le_trans ?_ (show dimension_formula_filtered_submodule_main_theorem g κ (def_total_weight g) (composite_bound_kappa_g κ g) (m + 1) (factorial_plus_M ((κ + 1) ^ g)) (g_times_expansion g) ≤ W_c1_eq_M1_c
        by omega)
      unfold dimension_formula_filtered_submodule_main_theorem
      gcongr)
  generalize B (4 * W_c1_eq_M1_c ^ 2) = T at hM ⊢
  have sigma_tendsto_at_top : T * 5 ≤ T * (4 * W_c1_eq_M1_c ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * W_c1_eq_M1_c ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_2
  obtain ⟨H, H0, gauge_maps_and_lattice_decompositions, lattice_reindexing_linear_maps, matrix_degree_bounds_and_growth⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (loc_degree_bound_monotone hQ h5) (fun l => loc_degree_bound_monotone hQ (reduction_coordinate_height_dichotomy l)) h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_2
  exact ⟨H, H0, gauge_maps_and_lattice_decompositions, loc_degree_bound_monotone m.le_succ lattice_reindexing_linear_maps, matrix_degree_bounds_and_growth⟩

def degree_bound_g (g : ℕ) : ℕ := degree_bound_formula_filtered_submodule_main_theorem g g (witt_frobenius_coefficient_filter.bound g g g) g g g g
def expanded_bound_g (g : ℕ) : ℕ := degree_bound_g g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem bound_achievability_theorem (hT : derivation_height_bounds) (h_bounded_height : main_theorem_statement_filtered_submodule_main_theorem) (h_homogeneous_in_ideal : homogenization_properties) (quad_bound : rename_multiply_height_bound_filtered_submodule_main_theorem_2) (hCD : rational_to_integer_clearing) (h_integ_implies_ub : cone_module_product_expansion)
    (hPR : padic_val_log_identity) (bounded_analytic : eval_bound_degree_k) : polynomial_to_number_field_transfer expanded_bound_g := by
  classical
  intro sum_lo_sq_times geometric_bound_sequence hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have term_neg_x : n ≤ g := by omega
  have bilinear_form_g_invariance : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have matrix_divisibility_implies_subspace_preservation : Fintype.card ζ ≤ g := by omega
  have four_element_fin_vector : Fintype.card φ ≤ g := by omega
  have pos : 0 < degree_bound_g g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have two_pow_le_ack_three : degree_bound_g g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + degree_bound_g g ≤
      degree_bound_g g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := h_bounded_height h_homogeneous_in_ideal quad_bound hCD h_integ_implies_ub hPR bounded_analytic σ ν ζ φ n k _ (degree_bound_g g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => witt_frobenius_coefficient_filter.main_existence_theorem_witt_frobenius_coefficient_filter hT h_homogeneous_in_ideal hn hk D b bi Q₀ R)
    (hM (independent_pair_structure σ ν φ) (depends_on_finitely_many_coords ζ φ) (Option σ) φ n (degree_bound_g g) (expanded_bound_g g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, expanded_bound_g]
      omega))
    (by
      unfold degree_bound_g degree_bound_formula_filtered_submodule_main_theorem witt_frobenius_coefficient_filter.bound
      gcongr)
  simp only [scaled_bound_bounded_model_framework_2, Function.comp]
  generalize geometric_bound_sequence (expanded_bound_g g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = expanded_bound_g g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [expanded_bound_g] at hS
  have sigma_tendsto_at_top : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (loc_degree_bound_monotone hQ h3)
    (fun f w => loc_degree_bound_monotone hQ (h4 f w)) h5 reduction_coordinate_height_dichotomy h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (z_sub_x_ne_zero w)

end bounded_height_framework.height_bound_implications.bounded_model_framework
