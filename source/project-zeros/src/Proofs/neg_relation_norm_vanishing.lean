module

public import Proofs.independent_galois_extension
public import Proofs.weighted_sum_distributivity
public import Proofs.restricted_function_eval
public import Proofs.partial_sum_triangle_bound
public import Proofs.energy_residual_bounds
public import Proofs.distance_height_bounds
public import Proofs.elliptic_curve_approximation
public import Proofs.norm_sum_approx_bound
public import Proofs.entropy_bound_number_field
public import Proofs.reduction_distance_bounds
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.neg_relation_norm_vanishing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem vanishing_of_R_operator (E : main_structure_spectral_character_approximation L) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q}
    (hf : E.parameter_size_constraints_complexity_degree_bounds m a q) (hX : uniform_random_variable X) : (E.ℛ.sieve_map_definition a q X).step_mean = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem sum_of_over_finset_neg_relation_norm_vanishing (E : main_structure_spectral_character_approximation L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (span_of_finset_pairwise s u).step_mean = ∑ i ∈ s, (u i).step_mean := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem vanishing_and_bound_for_small_elements : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.step_mean = 0 ∧ F.Y_sum_component.step_mean = 0 ∧ norm_from_origin F.p ≤ E.Z ^ κ' ∧ norm_from_origin F.Y_sum_component ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨nat_matrix_to_real, hR⟩ := exists_uniform_residual_bound (L := L)
  obtain ⟨cF, hF⟩ := existence_of_constants (L := L)
  refine ⟨κ + 2, nat_matrix_to_real + cF, fun E hE F hM => ?_⟩
  obtain ⟨h_good_regime, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_proper_analytic_45, -, -⟩ := vector_properties F
  have sub_bound : E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q := h_good_regime F.sigma_r_V (by simp) F.q (by simp)
  have bilinear_form_sub_left : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ := h_good_regime F.s (by simp) F.q₁ (by simp)
  have hfy : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ := h_good_regime F.y (by simp) F.q₁ (by simp)
  have h_upper_bound_7 : ∀ k, uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions k) := fun k => distance_and_height_bounds.local_zero_of_section E F.is_bounded_element_bounded_integer_matrix_constructions h_proper_analytic_45 k
  have hp0 : F.p.step_mean = 0 := by
    show (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, vanishing_of_R_operator E sub_bound hUX, sum_of_over_finset_neg_relation_norm_vanishing,
      Finset.sum_eq_zero fun k _ => vanishing_of_R_operator E bilinear_form_sub_left (h_upper_bound_7 k), add_zero]
  have h_nonzero_denominator : F.Y_sum_component.step_mean = 0 := by
    show (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)).step_mean = 0
    rw [sum_of_over_finset_neg_relation_norm_vanishing]
    exact Finset.sum_eq_zero fun k _ => vanishing_of_R_operator E hfy (h_upper_bound_7 k)
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hnr : ∀ {q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition a q X)
    nlinarith
  have hsum : ∀ a : bounded_measurable_function L, E.parameter_size_constraints_complexity_degree_bounds F.m a F.q₁ →
      norm_from_origin (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry.subadditivity_of_weight (E := E) Finset.univ fun k => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)
    have h2 : ∑ k : Fin F.M, norm_from_origin (E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (h_upper_bound_7 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have h_le_self_pow_2 : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ jac_det_field (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) jac_det_field, E.lower_bound_z]
  refine ⟨hp0, h_nonzero_denominator, ?_, ?_⟩
  · show norm_from_origin (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) ≤ _
    have h1 := spectral_character_approximation.prime_weight_entropy_bounds.norm_subadditive_norm_group_action_properties (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))
    have h2 := hnr sub_bound hUX
    have h3 := hsum F.s bilinear_form_sub_left
    linarith
  · have h3 := hsum F.y hfy
    have : norm_from_origin F.Y_sum_component ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) jac_det_field]

theorem existence_of_lower_bound_constant (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ inner_product_form (F.indexed_c j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ inner_product_form F.p F.C_normalized := by
  intro κ k
  obtain ⟨cF, hF⟩ := existence_of_constants (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨h_good_regime, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_proper_analytic_45, hUc, -⟩ := vector_properties F
  have h_upper_bound_7 : ∀ k, uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions k) := fun k => distance_and_height_bounds.local_zero_of_section E F.is_bounded_element_bounded_integer_matrix_constructions h_proper_analytic_45 k
  have sub_bound : E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q := h_good_regime F.sigma_r_V (by simp) F.q (by simp)
  have bilinear_form_sub_left : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ := h_good_regime F.s (by simp) F.q₁ (by simp)
  have hfc : E.parameter_size_constraints_complexity_degree_bounds F.m F.c F.q := h_good_regime F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q}
      {X' : product_finite_type → vec_mod_q E.w.D q'}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → E.parameter_size_constraints_complexity_degree_bounds F.m a' q' → uniform_random_variable X → uniform_random_variable X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨h_coeff_eq_5, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.pairwise_height_lower_bound hc1 ⟨h1, hn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha⟩ ⟨h_coeff_eq_5, hn', E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.chain_edge_lengths_positive.le (by positivity)
  have h_eps_bound_8 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := approximation_bounds_and_height_estimates.elliptic_curve_height_bound_approximation_bounds_and_height_estimates E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have poly_map_exists : F.p = E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ inner_product_form (F.indexed_c j) F.p := by
    intro j
    rw [poly_map_exists]
    have hb := additive_pairing (F.indexed_c j) (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))
    have ht := decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ (fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) (F.indexed_c j)
    have h0 : -ε ≤ inner_product_form (F.indexed_c j) (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) := hneg hfc sub_bound (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, inner_product_form (F.indexed_c j) (E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc bilinear_form_sub_left (hUc j) (h_upper_bound_7 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ inner_product_form F.p F.C := by
    have ht := decays_at_infinity_with_integrable_weight.finset_sum_le_fold Finset.univ F.indexed_c F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ inner_product_form F.p (F.indexed_c l) := fun l => by rw [inner_symm_normed_cone_structure]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, inner_product_form F.p (F.indexed_c l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : span_of_finset_pairwise Finset.univ F.indexed_c = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ inner_product_form F.p F.C_normalized := by
    have preservation : inner_product_form F.p F.C_normalized = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * inner_product_form F.p F.C := by
      show inner_product_form F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [inner_smul_right_normed_cone_structure]
    rw [preservation]
    push_cast
    have height_of_finite_family_nonneg : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have height_eq_one_when_in_ring : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 height_of_finite_family_nonneg
    have h5 := mul_le_of_le_one_left hK height_eq_one_when_in_ring
    linarith
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_factorization_6 : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have h_set_eq_2 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ jac_det_field
    have reduction_coordinate_height_dichotomy : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM reduction_coordinate_height_dichotomy (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have v_le_bound_expr : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have h_det_norm_lower_bound : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul h_factorization_6 h_eps_bound_8 hε0 (by positivity)
    linarith
  have h_j_bound_2 : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have z_sub_x_ne_zero : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.neg_relation_norm_vanishing

end
