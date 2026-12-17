module
public import Proofs.log_height_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_threshold_property

open Height MvPolynomial Module NumberField bounded_height_framework.V.algebraic_independence_bounding

theorem genus_degree_bound {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ bounding_function_admissible_structure_main_existence g n ∧
      2 * (n + 1) * D ≤ bounding_function_admissible_structure_main_existence g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_g4_le_a : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have iterate_bound_7 : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have parametric_hypotheses_imply_cardinality_bound := Nat.mul_le_mul_left (n + 1) hg3
  have pair_four_eq_and := Nat.mul_le_mul_left (n + 1) h_g4_le_a
  have G_property_7 := Nat.mul_le_mul_left (n + 1) iterate_bound_7
  unfold bounding_function_admissible_structure_main_existence
  constructor
  · nlinarith
  · nlinarith

theorem iterated_growth_bound_tensor_evaluation_height_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + bounding_function_admissible_structure_main_existence g n + M) +
      explicit_upper_bound g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.thousand_le_double_iterate b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.le_iterate_self 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.le_iterate_self 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.iterate_G_sum_bound 2 b)
  have analytic_zeta_polynomial_dependence_result : g ^ 4 ≤ G^[3] b := hG.two_pow_q_le_C hgb (c 4 (by norm_num) 2 le_rfl)
  have eta2_over_eta3_cubed : g ^ 3 ≤ G^[3] b := hG.two_pow_q_le_C hgb (c 3 (by norm_num) 2 le_rfl)
  have main_theorem_chain_3_main_implication_chains : 4 * g ^ 4 ≤ G^[4] b := hG.dual_scalar_mul_le (c 4 (by norm_num) 3 (by norm_num)) analytic_zeta_polynomial_dependence_result
  have ultraproduct_germs_and_hyperfilter : D ≤ G^[4] b := hD.trans (hG.dual_scalar_mul_le (c 2 (by norm_num) 3 (by norm_num)) eta2_over_eta3_cubed)
  have symmetric_maps_and_von_mangoldt_structure : D + 1 ≤ G^[5] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ultraproduct_germs_and_hyperfilter (c 1 (by norm_num) 4 (by norm_num))
  have opaque_ten_hypothesis_implication_chain : 8 * g ^ 4 ≤ G^[4] b := hG.dual_scalar_mul_le (c 8 (by norm_num) 3 (by norm_num)) analytic_zeta_polynomial_dependence_result
  have bilinear_vanishing_main_implication : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings opaque_ten_hypothesis_implication_chain (c 1 (by norm_num) 4 (by norm_num))
  have degree_triple : 2 * (n + 1) ≤ G^[3] b := hG.dual_scalar_mul_le (c 2 (by norm_num) 2 le_rfl) hn1
  have galois_analytic_div : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.dual_scalar_mul_le (hG.up degree_triple (by norm_num)) bilinear_vanishing_main_implication
  have h_entropy_bound_5 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.dual_scalar_mul_le galois_analytic_div (hG.up ultraproduct_germs_and_hyperfilter (by norm_num))
  have h_bound_le_iterate : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_entropy_bound_5 (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hgb (c 1 (by norm_num) 2 le_rfl)
  have secondary_hypotheses_implication : (g + 1) ^ 8 ≤ G^[4] b := hG.two_pow_q_le_C g1 (c 8 (by norm_num) 3 (by norm_num))
  have lam_ge_hundred : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.dual_scalar_mul_le (c 100 (by norm_num) 4 (by norm_num)) secondary_hypotheses_implication
  have hn' : bounding_function_admissible_structure_main_existence g n ≤ G^[6] b := hG.dual_scalar_mul_le lam_ge_hundred (hG.up hn1 (by norm_num))
  have hb' : g + bounding_function_admissible_structure_main_existence g n + M ≤ G^[8] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + bounding_function_admissible_structure_main_existence g n + M) ≤ G^[10] b :=
    hG.dual_scalar_mul_le (hG.up h_bound_le_iterate (by norm_num)) (hG.apply_G_le_next_iterate hb')
  have prod_card_le_T : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.dual_scalar_mul_le ha hb)
  have pi_card_le_T : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.two_pow_q_le_C hb ha)
  have rat_func_finite_dimensional : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have matrix_norm_nilpotence_and_rational_coefficients : Nat.card (Fin g → Fin M) ≤ G^[3] b := pi_card_le_T (rat_func_finite_dimensional hgb) (rat_func_finite_dimensional hMb)
  have cover_data_lift_frame_transfer : Nat.card (derivation_rank_kernel_structure g M) ≤ G^[4] b := prod_card_le_T matrix_norm_nilpotence_and_rational_coefficients matrix_norm_nilpotence_and_rational_coefficients
  have h_card_le_iterate : Nat.card (even_indexed_pair_type g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans cover_data_lift_frame_transfer
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × even_indexed_pair_type g M →
      Fin (D + 1)) ≤ G^[7] b :=
    pi_card_le_T (rat_func_finite_dimensional (hG.up galois_analytic_div le_rfl)) (pi_card_le_T (prod_card_le_T (rat_func_finite_dimensional main_theorem_chain_3_main_implication_chains) h_card_le_iterate) (rat_func_finite_dimensional symmetric_maps_and_von_mangoldt_structure))
  have iterated_tower_bounds : Nat.card (Fin (4 * g ^ 4) → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) ≤ G^[6] b :=
    pi_card_le_T (rat_func_finite_dimensional (hG.up main_theorem_chain_3_main_implication_chains (by norm_num))) (prod_card_le_T cover_data_lift_frame_transfer cover_data_lift_frame_transfer)
  have approximation_hypotheses_valuation_definitions : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → even_indexed_pair_type g M) ×
      Fin g) ≤ G^[8] b :=
    pi_card_le_T (rat_func_finite_dimensional h_entropy_bound_5) (prod_card_le_T (rat_func_finite_dimensional (hG.up main_theorem_chain_3_main_implication_chains (by norm_num)))
      (prod_card_le_T (pi_card_le_T (rat_func_finite_dimensional (hG.up hgb (by norm_num))) h_card_le_iterate) (rat_func_finite_dimensional (hG.up hgb (by norm_num)))))
  have hS : explicit_upper_bound g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    prod_card_le_T (hG.up T1 (by norm_num)) (prod_card_le_T (hG.up iterated_tower_bounds (by norm_num)) approximation_hypotheses_valuation_definitions)
  exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings t1 hS) (by norm_num)

theorem main_theorem_combination_tensor_evaluation_height_bounds (hL : is_linear_map_property) (hS : tensor_nonvanishing_property) (hP : tensor_product_factorization_tensor_evaluation_height_bounds)
    (hC : determinant_substitution_identity_tensor_evaluation_height_bounds_3) : combined_threshold_property := by
  intro M₁ G G' hGG' hsep h_approx_bound_11 cl_plus_aj_bound g n hg
  obtain ⟨hpos, h_separation_bound⟩ := hsep g (bounding_function_admissible_structure_main_existence g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ log_height_eq_2 D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨h_last_component_22, group_prop_last⟩ := genus_degree_bound (n := n) hD
  have hconst := iterated_growth_bound_tensor_evaluation_height_bounds hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, h_approx_bound_9⟩ := (cl_plus_aj_bound g (bounding_function_admissible_structure_main_existence g n) hg).2 M hM hdvd τ hτ L i y hy
  have construction_bound := height_bound_main_tensor_evaluation_height_bounds hL hS hP hC (n' := bounding_function_admissible_structure_main_existence g n) (m := m) hτ i H Λ
    log_height_eq_2 hD0 Ψ hΨ hhom (by omega)
    (h_separation_bound M hM hdvd τ hτ L i y hy)
    ((h_approx_bound_11 g (bounding_function_admissible_structure_main_existence g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have log_height_div : proportional_to_embedding i (fun E : Fin g → even_indexed_pair_type g M =>
      determinant_of_column_matrix M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [determinant_factorization_via_embedding i log_height_eq_2 E]⟩
  have ideal_restriction_norm_bound := h_approx_bound_9 _ log_height_div
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ logHeight y := logHeight_nonneg _
  have tower_degree_lower_bound : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (bounding_function_admissible_structure_main_existence g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (bounding_function_admissible_structure_main_existence g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ group_prop_last
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have h_log_le_3 : Real.log (explicit_upper_bound g M D m) ≤ explicit_upper_bound g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have h_const_bound : ((m * D + 1 : ℕ) : ℝ) * G (g + bounding_function_admissible_structure_main_existence g n + M) + explicit_upper_bound g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ideal_restriction_norm_bound) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε height_bound_with_discriminant_height_and_lattice_definitions
  have coeff_map_ideal_image := mul_le_mul_of_nonneg_right (by linarith [h_const_bound, h_log_le_3] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + bounding_function_admissible_structure_main_existence        g n + M) + Real.log (explicit_upper_bound g M D m) ≤ G' (g + n + M)) tower_degree_lower_bound
  have homogeneous_ideal_membership : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) tower_degree_lower_bound) hm1
  push_cast at construction_bound coeff_map_ideal_image
  have etale_subring_valuation : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * log_height_of_polynomial (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × even_indexed_pair_type g M) L) := by
    linarith
  exact le_of_mul_le_mul_left etale_subring_valuation (by linarith)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_threshold_property
