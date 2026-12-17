module
public import Proofs.extension_data_structure
public import Proofs.galois_field_decomposition
public import Proofs.lattice_approx_uniform
public import Proofs.bilinear_distance_bounds
public import Proofs.equivariant_lattice_pairing
public import Proofs.operator_norm_and_concentration
public import Proofs.energy_residual_bounds
public import Proofs.indexed_set_disjointness
public import Proofs.perturbation_inner_product_bounds
public import Proofs.interpolation_group_action
public import Proofs.density_parameter_bound
public import Proofs.field_data_coefficient_formulas
public import Proofs.zmod_approximation_lift
public import Proofs.sc_nonneg_monotone_lift
public import Proofs.good_exponent_existence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension.isometric_norm_quadratic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem opaque_property_downward_closed {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only} {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L}
    {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : auxiliary_hypotheses_structure w G c' sc g p₀ approximation_step_frobenius_approximation_convergence) : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  obtain ⟨⟨⟨⟨he, term_dkpmwk⟩, hW⟩, det_bound⟩, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, term_dkpmwk⟩, integral_section_main.property_downward_in_c hW hT hc⟩, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w det_bound hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, ?_, eval_sum_result⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hc) (pow_nonneg sc.sc_Y_component_nonneg _)) h_sub_ne_zero

theorem opaque_distance_squared_bound {h : masking_structure L} {cp : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h cp p) {y y' : h.W.M.F}
    (hy : y.step_mean = 0) (hy' : y'.step_mean = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.base_point (t₀ • y)) (S.base_point (t₀ • y')) ≤ w) :
    dist (S.residual_map y) (S.residual_map y') ^ 2 ≤ (norm_from_origin y + norm_from_origin y') * (w + 2) / t₀ := by
  have h1 := spectral_character_approximation.dense_embedding_data.dist_sq_bound_via_scaled S.res hy hy' ht hw
  have h2 := spectral_character_approximation.dense_embedding_data.dist_sq_bound_via_scaled S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.residual_map y) (S.residual_map y') = dist (S.residual_map y') (S.residual_map y) := dist_comm _ _
  have e : (norm_from_origin y + norm_from_origin y') * (w + 2) / (t₀ : ℝ) =
      (2 * norm_from_origin y * (w + 2) / t₀ + 2 * norm_from_origin y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.residual_map y) (S.residual_map y') ^ 2 ≤ norm_from_origin y' ^ 2 - norm_from_origin y ^ 2 + 2 * norm_from_origin y * (w + 2) / t₀ at h1
  change dist (S.residual_map y') (S.residual_map y) ^ 2 ≤ norm_from_origin y ^ 2 - norm_from_origin y' ^ 2 + 2 * norm_from_origin y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem isometric_smul_pairing_identity {X : Type} [MetricSpace X] [normed_smul_metric_space X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] (g : equiv_relabeling_as_monodromy_matrix)
    (a b : X) (ha : norm_from_origin (g⁻¹ • a) = norm_from_origin a) (hb : norm_from_origin (g • b) = norm_from_origin b) : inner_product_form (g⁻¹ • a) b = inner_product_form a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold inner_product_form; rw [ha, hb, hd]

theorem weighted_product_bound_isometric_norm_quadratic_bounds (k : ℕ) {Z T n e β x x' w : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (quadratic_form_real_part_nonnegativity : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (h_nonempty_3 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have jac_det_field : (1 : ℝ) ≤ Z := by linarith
  have h_z_nonneg : (0 : ℝ) < Z := by linarith
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have beta_ne_zero : 0 < β := lt_of_lt_of_le valuation_subring_integral hβ
  have h_last_result : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ jac_det_field
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ beta_ne_zero valuation_subring_integral]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw valuation_subring_integral.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ valuation_subring_integral.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ valuation_subring_integral).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg quadratic_form_real_part_nonnegativity beta_ne_zero.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn beta_ne_zero.le
    have reduction_coordinate_height_dichotomy : β ≤ Z ^ 3 * β := le_mul_of_one_le_left beta_ne_zero.le h_last_result
    nlinarith
  have h_four_le_b_pow : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) beta_ne_zero.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ valuation_subring_integral, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right h_four_le_b_pow (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem delta_quadratic_bound (k : ℕ) {Z δ a b : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (corollary_Q : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have jac_det_field : (1 : ℝ) ≤ Z := by linarith
  have h_z_nonneg : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with boolean_component_weight
  have hu0 : 0 < u := by positivity
  have cons_le_sum_pairs : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have h_uv_le_one : u * v ≤ 1 := mul_le_one₀ hu1 cons_le_sum_pairs.le hv1
  have iterate_height_growth : Z ≤ Z ^ 4 := le_self_pow₀ jac_det_field (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) iterate_height_growth
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have h_v_pow_le_x_pow : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have h_v_in_z : v * Z ^ 4 * Z = 1 := by rw [← h_v_pow_le_x_pow]; ring
  have h_nonneg_product_31 : 0 ≤ v * Z ^ 4 := by positivity
  have h_v_z_bound : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg h_nonneg_product_31 (sub_nonneg.2 one_point_weighted_sum_probabilistic_independence_bounds)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left h_v_z_bound (by positivity)
    _ ≤ u / 3 := by linarith

end spectral_character_approximation.density_estimate_extension.isometric_norm_quadratic_bounds

namespace spectral_character_approximation.density_estimate_extension.isometric_norm_quadratic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonneg_square_le_implies_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem norm_finite_sum_le_sum_norms {E : main_structure_spectral_character_approximation L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.subadditivity_of_seminorm _ _).trans (add_le_add le_rfl ih)

theorem norm_range_sum_bound {E : main_structure_spectral_character_approximation L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, norm_from_origin (u k) ≤ Z) : norm_from_origin (span_of_finset_pairwise (Finset.range n) u) ≤ n * Z := by
  refine (norm_finite_sum_le_sum_norms _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => norm_from_origin (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem norm_smul_eq_norm_isometric_norm_quadratic_bounds (E : main_structure_spectral_character_approximation L) (g : equiv_relabeling_as_monodromy_matrix) (x : E.w.W.M.F) : norm_from_origin (g • E.S.residual_map x) = norm_from_origin (E.S.residual_map x) := by
  rw [← spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action (S := E.S) g x, spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm, spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm,
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.interpolation_group_action.group_action_invariant_interpolation_group_action]

end spectral_character_approximation.density_estimate_extension.isometric_norm_quadratic_bounds

namespace spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_approximation_inequality_approximation_perturbation_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r F → ∀ h_filtration_3 : ℕ, cF ≤ h_filtration_3 → ∀ (K : extension_data_structure E m r F h_filtration_3) (j : Fin 2),
      inner_product_form (E.S.residual_map (build_moment_sequence_via_M E.ℛ K.G K.C.weighted_step_function)) (E.eval_S (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ inner_product_form (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) (K.g j • (E.eval_S (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.lattice_approximation_and_height_bounds.uniform_constant_exists_lattice_approximation_and_height_bounds_3 hH
  obtain ⟨tuple_x, hb⟩ := spectral_character_approximation.lattice_approximation_and_height_bounds.dist_bound_two_approximants (L := L) c₀
  obtain ⟨cs, hs⟩ := spectral_character_approximation.lattice_approximation_and_height_bounds.dist_bound_gamma_transformed_approximant (L := L) c₀
  obtain ⟨cn, hn⟩ := main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨max cn (2 * k + 20), max tuple_x cs, ?_⟩
  intro E hE m r F hm1 witt_map_eq hmn hr1 h_lin_indep_3 hch h_filtration_3 hcF K j
  have h_sym := hn E (hE.mono (le_max_left _ _))
  have intro_hypothesis := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := intro_hypothesis.2.1
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have beta_in_t : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
    exact (le_self_pow₀ analytic_approx (by omega)).trans E.beta_T_bounds.1.2.2.2.1
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact h_lin_indep_3
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have h_main_implication_2 : ∀ i ≤ K.G.n, bounded_measurable_function.is_pull_family E.g m (K.C.weighted_step_function i) := by
    intro i hi
    rw [K.step_value_eq_word i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact spectral_character_approximation.indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.sieve_map_definition (K.C.weighted_step_function (K.G.n - i)) (K.G.modulus_exponent_shifted i) (K.G.X i)).step_mean = 0 ∧
      norm_from_origin (E.ℛ.sieve_map_definition (K.C.weighted_step_function (K.G.n - i)) (K.G.modulus_exponent_shifted i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction.field_data_projection_and_coefficient_formulas.X_k_measurable K.G hi
    have ht := K.to_witness (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨is_nonpositive_on_special_set.step_mean (E.ℛ.apply_satisfies _ ht ha hu), isometric_norm_quadratic_bounds.nonneg_square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg ?_⟩
    exact h_sym m _ _ _ ⟨hm1, hmn, witt_map_eq, h_main_implication_2 _ (Nat.sub_le _ _), ha⟩ hu
  have b_le_approximation : ∀ i < K.G.n, (E.ℛ.sieve_map_definition (K.C.weighted_step_function (K.G.n - i)) (K.G.M i)
      (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M i) (K.G.lambda_at_least_100 i ω))).step_mean = 0 ∧
      norm_from_origin (E.ℛ.sieve_map_definition (K.C.weighted_step_function (K.G.n - i)) (K.G.M i) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M i) (K.G.lambda_at_least_100 i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.m_k_valid_for_k_le_n hi.le
    have ht := K.to_witness (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨is_nonpositive_on_special_set.step_mean (E.ℛ.apply_satisfies _ ht ha hu), isometric_norm_quadratic_bounds.nonneg_square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg ?_⟩
    exact h_sym m _ _ _ ⟨hm1, hmn, witt_map_eq, h_main_implication_2 _ (Nat.sub_le _ _), ha⟩ hu
  set X := build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function with h_ratio_quantity_eq
  set derivation_wronskian_galois_invariance := build_moment_sequence_via_M E.ℛ K.G K.C.weighted_step_function with b_def
  set residual_vector := E.eval_S (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) with hy0
  have h_log_height_nonneg_4 : X.step_mean = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.sum_vanishes E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : derivation_wronskian_galois_invariance.step_mean = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.sum_vanishes E.w _ _ fun i hi => (b_le_approximation i (Finset.mem_range.mp hi)).1
  have h_n_plus_one_x_lt_one : norm_from_origin X ≤ E.Z ^ 4 := by
    refine (isometric_norm_quadratic_bounds.norm_range_sum_bound (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_z_nonneg
      _ = E.Z ^ 4 := by ring
  have h_polarization : norm_from_origin derivation_wronskian_galois_invariance ≤ E.Z ^ 4 := by
    refine (isometric_norm_quadratic_bounds.norm_range_sum_bound (E := E) _ _ fun i hi => (b_le_approximation i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_z_nonneg
      _ = E.Z ^ 4 := by ring
  have pi_norm_eq_one : norm_from_origin residual_vector ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.m_k_valid_for_k_le_n (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, main_structure_spectral_character_approximation.eval_S, spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm]
    refine isometric_norm_quadratic_bounds.nonneg_square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg ?_
    exact h_sym m _ _ _ ⟨hm1, hmn, witt_map_eq, spectral_character_approximation.indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := isometric_norm_quadratic_bounds.opaque_property_downward_closed (le_trans (le_max_left _ _) hcF) K.field_holds_lipschitz_homomorphism_fiber_function
  have bilinear_form_sub_left := isometric_norm_quadratic_bounds.opaque_property_downward_closed (le_trans (le_max_right _ _) hcF) K.field_holds_lipschitz_homomorphism_fiber_function
  have h_det_norm_lower_bound := hb E.w E.cp E.p E.S E.sc E.g K.approximation_step_frobenius_approximation_convergence K.G m K.C E.nat_matrix_to_real E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.to_witness K.adm
  have h_approx_cond_14 := hs E.w E.cp E.p E.S E.sc E.g K.approximation_step_frobenius_approximation_convergence K.G m K.C E.nat_matrix_to_real E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) bilinear_form_sub_left
    K.to_witness K.adm (K.G.sign_order_encard_bounds j.1) (Or.inr ⟨j.1, by rw [K.S_N_recurrence]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have height_of_finite_family_nonneg : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 beta_ne_zero
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ beta_ne_zero.le
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.linear_log_cubic_bound
  have exists_lift_with_decomposition : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have h_delta_nonneg_3 : 0 ≤ δ := by positivity
  have moller_column_decomposition : dist (E.S.residual_map X) (E.S.residual_map derivation_wronskian_galois_invariance) ≤ δ := by
    have h := isometric_norm_quadratic_bounds.opaque_distance_squared_bound E.S h_log_height_nonneg_4 hB0 height_of_finite_family_nonneg (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact h_det_norm_lower_bound)
    rw [hc0] at h
    refine isometric_norm_quadratic_bounds.nonneg_square_le_implies_le dist_nonneg h_delta_nonneg_3 (h.trans ?_)
    refine isometric_norm_quadratic_bounds.weighted_product_bound_isometric_norm_quadratic_bounds k one_point_weighted_sum_probabilistic_independence_bounds hZT quadratic_form_real_part_nonnegativity hnr he0 he1 beta_in_t (norm_nonneg_normed_cone_structure_3 _) h_n_plus_one_x_lt_one (norm_nonneg_normed_cone_structure_3 _) h_polarization (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have modular_difference_expression_derivative : dist (E.S.residual_map (K.g j • X)) (E.S.residual_map X) ≤ δ := by
    have hm' : (K.g j • X).step_mean = 0 := (E.w.W.invariant_under_group_action_admissible_group_action_2 (K.g j) X).trans h_log_height_nonneg_4
    have h := isometric_norm_quadratic_bounds.opaque_distance_squared_bound E.S hm' h_log_height_nonneg_4 height_of_finite_family_nonneg h_approx_cond_14
    rw [hc0, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.interpolation_group_action.group_action_invariant_interpolation_group_action] at h
    refine isometric_norm_quadratic_bounds.nonneg_square_le_implies_le dist_nonneg h_delta_nonneg_3 (h.trans ?_)
    exact isometric_norm_quadratic_bounds.weighted_product_bound_isometric_norm_quadratic_bounds k one_point_weighted_sum_probabilistic_independence_bounds hZT quadratic_form_real_part_nonnegativity hnr he0 he1 beta_in_t (norm_nonneg_normed_cone_structure_3 _) h_n_plus_one_x_lt_one (norm_nonneg_normed_cone_structure_3 _) h_n_plus_one_x_lt_one exists_lift_with_decomposition le_rfl
  have hΦ : dist (E.S.residual_map derivation_wronskian_galois_invariance) ((K.g j)⁻¹ • E.S.residual_map X) ≤ 2 * δ := by
    have e1 : dist (E.S.residual_map X) ((K.g j)⁻¹ • E.S.residual_map X) = dist (E.S.residual_map (K.g j • X)) (E.S.residual_map X) := by
      rw [← dist_smul (K.g j) (E.S.residual_map X) ((K.g j)⁻¹ • E.S.residual_map X), smul_inv_smul,
        spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action (S := E.S)]
    calc dist (E.S.residual_map derivation_wronskian_galois_invariance) ((K.g j)⁻¹ • E.S.residual_map X)
        ≤ dist (E.S.residual_map derivation_wronskian_galois_invariance) (E.S.residual_map X) + dist (E.S.residual_map X) ((K.g j)⁻¹ • E.S.residual_map X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add moller_column_decomposition modular_difference_expression_derivative
      _ = 2 * δ := by ring
  have hip := perturbation_bound_both (Φ := (K.g j)⁻¹ • E.S.residual_map X) (Φ' := E.S.residual_map derivation_wronskian_galois_invariance) (y := residual_vector) (y' := residual_vector) (δ₂ := 0)
    (G := inner_product_form (E.S.residual_map derivation_wronskian_galois_invariance) residual_vector) (ε := 0) hΦ (by simp) (by simp)
  have heq : inner_product_form ((K.g j)⁻¹ • E.S.residual_map X) residual_vector = inner_product_form (E.S.residual_map X) (K.g j • residual_vector) :=
    isometric_norm_quadratic_bounds.isometric_smul_pairing_identity (K.g j) _ _ (isometric_norm_quadratic_bounds.norm_smul_eq_norm_isometric_norm_quadratic_bounds E _ _) (isometric_norm_quadratic_bounds.norm_smul_eq_norm_isometric_norm_quadratic_bounds E _ _)
  have h_sum_bound_3 := isometric_norm_quadratic_bounds.delta_quadratic_bound k (a := norm_from_origin residual_vector) (b := norm_from_origin (E.S.residual_map derivation_wronskian_galois_invariance)) one_point_weighted_sum_probabilistic_independence_bounds hδ (norm_nonneg_normed_cone_structure_3 residual_vector) pi_norm_eq_one (norm_nonneg_normed_cone_structure_3 _)
    (by rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm]; exact h_polarization)
  rw [heq] at hip
  linarith [hip, h_sum_bound_3]

end spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry

end
