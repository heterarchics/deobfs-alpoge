module

public import Proofs.height_function_structure
public import Proofs.bilinear_form_lipschitz_bounds
import Proofs.reduction_map_monotonicity
import Proofs.inner_product_boxplus_ops
import Proofs.projection_orth_decomp
import Proofs.bracket_convexity_bound
import Proofs.lipschitz_bilinear_bound

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

theorem map_addition_error_bound (Z : reduction_data_field_valuation_galois B ι R) (y z : M.F) :
    dist (Z.field_map (y ⊞₂ z)) (Z.field_map y ⊞₂ Z.field_map z) ^ 2 ≤
      2 * (inner_product_form (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of - inner_product_form y.is_rat_of z.is_rat_of) := by
  have hM : entropy_decomposition_determinant.top_val (M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans B.sub_unit_trivial
  have hR : entropy_decomposition_determinant.top_val (R.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans Z.top_val_eq_one_2
  obtain ⟨m1, n1⟩ := Z.restriction_preserves_invariants y
  obtain ⟨double_poly_map, composite_ceil⟩ := Z.restriction_preserves_invariants z
  obtain ⟨-, degree_triple⟩ := Z.restriction_preserves_invariants (y ⊞₂ z)
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hR, step_function_structure_entropy_decomposition_determinant.proj_mul_sub hM, m1, double_poly_map]
  have i_two_ge_one := Z.integral_monotone_in_distance (y ⊞₂ z) y
  have alpha_plus_three_le_two_pow_i_two := Z.integral_monotone_in_distance (y ⊞₂ z) z
  have index_type_d_lower_bound_one := additive_pairing (Z.field_map (y ⊞₂ z)) (Z.field_map y) (Z.field_map z)
  have e1 := inner_product_identities.inner_op_left y z
  have e2 := inner_product_identities.inner_op_left z y
  rw [op_commutativity z y] at e2
  have choice_2_aI1_n1_le_k0_2T := norm_sq_expansion y z
  have choice_a_n1_bound := norm_sq_expansion (Z.field_map y) (Z.field_map z)
  rw [n1, composite_ceil] at choice_a_n1_bound
  have d := dist_sq_expansion_normed_cone_structure (Z.field_map (y ⊞₂ z)) (Z.field_map y ⊞₂ Z.field_map z)
  rw [degree_triple] at d
  have c1 := inner_symm_normed_cone_structure (y ⊞₂ z) y
  have c2 := inner_symm_normed_cone_structure (y ⊞₂ z) z
  have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure z y
  nlinarith

theorem bilinear_lower_bound_lattice_pairing_reduction (Z : reduction_data_field_valuation_galois B ι R) {w y z : M.F} (hw : w.step_mean = 0) (hy : y.step_mean = 0) (hz : z.step_mean = 0) :
    B.pair_equiv_fin_mul.b w (B.pair_equiv_fin_mul.base_point y) + inner_product_form w z -
        norm_from_origin w * √(2 * (inner_product_form (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of - inner_product_form y z + 2 * norm_from_origin z)) ≤
      B.pair_equiv_fin_mul.b w (B.pair_equiv_fin_mul.base_point (y ⊞₂ z)) := by
  have hb := additive_combinatorics_sieve.bump_function_inequality B.pair_equiv_fin_mul hw hy hz
  have hu := field_bridge_data.pl_b_scaled_bound Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hz] at hu
  have c1 := inner_symm_normed_cone_structure (Z.field_map z).is_rat_of (Z.field_map y).is_rat_of
  have c2 := inner_symm_normed_cone_structure z y
  have hd : 2 * additive_combinatorics_sieve.negative_inner_sum B.pair_equiv_fin_mul z y ≤ 2 * (inner_product_form (Z.field_map y).is_rat_of (Z.field_map z).is_rat_of - inner_product_form y z + 2 * norm_from_origin z) := by
    unfold additive_combinatorics_sieve.negative_inner_sum
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (norm_nonneg_normed_cone_structure_3 w)
  linarith

theorem dist_sq_bound_via_scaled (Z : reduction_data_field_valuation_galois B ι R) {y y' : M.F} (hy : y.step_mean = 0) (hy' : y'.step_mean = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.pair_equiv_fin_mul.base_point (t₀ • y)) (B.pair_equiv_fin_mul.base_point (t₀ • y')) ≤ w) :
    dist (Z.field_map y) (Z.field_map y') ^ 2 ≤ norm_from_origin y' ^ 2 - norm_from_origin y ^ 2 + 2 * norm_from_origin y * (w + 2) / t₀ := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t₀ := ht
  have h_bound_104 : (t₀ • y).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy, mul_zero]
  have h_step_mean_zero_6 : (t₀ • y').step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy', mul_zero]
  have h1 := (B.pair_equiv_fin_mul.inner_product_and_distance_inequality y (t₀ • y)).1
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_bound_104, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm] at h1
  have h2 := additive_combinatorics_sieve.b_lipschitz_in_n_additive_combinatorics_sieve B.pair_equiv_fin_mul hy (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (t₀ • y) (t₀ • y)).2.1
    (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := field_bridge_data.pl_b_scaled_bound Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.restriction_preserves_invariants y
  obtain ⟨double_poly_map, composite_ceil⟩ := Z.restriction_preserves_invariants y'
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve (m1.trans hy), additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve (double_poly_map.trans hy')] at h3
  have d := dist_sq_expansion_normed_cone_structure (Z.field_map y) (Z.field_map y')
  rw [n1, composite_ceil] at d
  have hw' := mul_le_mul_of_nonneg_left hw (norm_nonneg_normed_cone_structure_3 y)
  have key : (t₀ : ℝ) * norm_from_origin y ^ 2 ≤ t₀ * inner_product_form (Z.field_map y) (Z.field_map y') + norm_from_origin y * w + 2 * norm_from_origin y := by linarith
  set X := 2 * norm_from_origin y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * norm_from_origin y * (w + 2) := by rw [hX]; field_simp
  have degree_formula_local_embedding_approximation : 0 ≤ inner_product_form (Z.field_map y) (Z.field_map y') - norm_from_origin y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc height_of_finite_family_nonneg
    nlinarith
  linarith

theorem bilinear_sum_inequality {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hz : z.step_mean = 0)
    (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hn : v.lub_value n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * t) -
        (additive_combinatorics_sieve.negative_inner_sum v ((2 * t) • y) ((2 * t) • z) + additive_combinatorics_sieve.negative_inner_sum v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        norm_from_origin (y ⊞₂ z) *
          √((additive_combinatorics_sieve.negative_inner_sum v ((2 * t) • y) ((2 * t) • z) + additive_combinatorics_sieve.negative_inner_sum v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with h_s_def
  set Y := (2 * t) • y with hY
  set structured_filtration_data := (2 * t) • z with one_point_weighted_sum_probabilistic_independence_bounds
  set Δ := additive_combinatorics_sieve.negative_inner_sum v Y structured_filtration_data + additive_combinatorics_sieve.negative_inner_sum v structured_filtration_data Y with hΔ
  have height_of_finite_family_nonneg : (0 : ℝ) < t := ht
  have eval_option_bound : Y.step_mean = 0 := by rw [hY, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy, mul_zero]
  have digit_weighted_surjective : structured_filtration_data.step_mean = 0 := by rw [one_point_weighted_sum_probabilistic_independence_bounds, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hz, mul_zero]
  have aeval_homogeneous_scaling_span_integrality_transcendence : s.step_mean = 0 := by rw [h_s_def, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy, hz, add_zero]
  have measurable_g : (t • s).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, aeval_homogeneous_scaling_span_integrality_transcendence, mul_zero]
  have half_r_s_eq : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : convex_comb_preserved Y structured_filtration_data (1 / 2) = t • s := by
    rw [geodesic_eq_op _ _ half_r_s_eq]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, one_point_weighted_sum_probabilistic_independence_bounds, smul_smul, smul_smul, h3, h_s_def, smul_dist_add]
  have h_sl3_instance := (v.inner_product_and_distance_inequality Y Y).2 n hn
  have h_omega_bound_2 := (v.inner_product_and_distance_inequality structured_filtration_data structured_filtration_data).2 n hn
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve eval_option_bound] at h_sl3_instance
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve digit_weighted_surjective] at h_omega_bound_2
  have right_gap_positive_part_langlands_T_sequence_bounds : v.b Y n = 2 * t * v.b y n := by
    have h := v.b_scales_linearly (2 * t) 0 y n
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
    rw [hY, h]
    push_cast
    ring
  have h_basis_2 : v.b structured_filtration_data n = 2 * t * v.b z n := by
    have h := v.b_scales_linearly (2 * t) 0 z n
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
    rw [one_point_weighted_sum_probabilistic_independence_bounds, h]
    push_cast
    ring
  have param_b_n_k_product : norm_from_origin Y = 2 * t * norm_from_origin y := by rw [hY, norm_smul_nnreal]; push_cast; ring
  have h_norm_eq_2 : norm_from_origin structured_filtration_data = 2 * t * norm_from_origin z := by rw [one_point_weighted_sum_probabilistic_independence_bounds, norm_smul_nnreal]; push_cast; ring
  rw [right_gap_positive_part_langlands_T_sequence_bounds, param_b_n_k_product] at h_sl3_instance
  rw [h_basis_2, h_norm_eq_2] at h_omega_bound_2
  have h_dist_eq : dist Y structured_filtration_data = 2 * t * dist y z := by rw [hY, one_point_weighted_sum_probabilistic_independence_bounds, normed_smul_metric_space.dist_smul_nnreal]; push_cast; ring
  have h_weyl_norm := additive_combinatorics_sieve.dist_sq_lower_bound_via_b v eval_option_bound digit_weighted_surjective
  rw [h_dist_eq] at h_weyl_norm
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (v.base_point Y) (v.base_point structured_filtration_data) n half_r_s_eq
  have h_fiberwise_renaming : dist (v.base_point (t • s)) (v.base_point Y) ≤ dist (t • s) Y := by
    have h := (v.g_lipschitz_and_bilinear_bound (t • s) Y).1
    rwa [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve measurable_g, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve eval_option_bound] at h
  have h_u_mem_2 : dist (v.base_point (t • s)) (v.base_point structured_filtration_data) ≤ dist (t • s) structured_filtration_data := by
    have h := (v.g_lipschitz_and_bilinear_bound (t • s) structured_filtration_data).1
    rwa [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve measurable_g, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve digit_weighted_surjective] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y structured_filtration_data ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 Y structured_filtration_data Y half_r_s_eq
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist structured_filtration_data (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y structured_filtration_data ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 Y structured_filtration_data structured_filtration_data half_r_s_eq
    rw [dist_self, hG, dist_comm structured_filtration_data Y] at h
    nlinarith [h]
  have card_product_le_bound : dist (v.base_point (t • s)) (v.base_point Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y structured_filtration_data ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_fiberwise_renaming 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have bound_a_pow_c : dist (v.base_point (t • s)) (v.base_point structured_filtration_data) ^ 2 ≤ (1 / 2) ^ 2 * dist Y structured_filtration_data ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg h_u_mem_2 2
    rw [dist_comm (t • s) structured_filtration_data] at h
    linarith
  rw [h_dist_eq] at card_product_le_bound bound_a_pow_c
  have busemann_bound := convex_combination_distance_bound_convex_geometry_busemann_2 (v.base_point Y) (v.base_point structured_filtration_data) (v.base_point (t • s)) half_r_s_eq
  have scaled_product_param : 0 ≤ Δ := add_nonneg (additive_combinatorics_sieve.difference_nonneg v eval_option_bound digit_weighted_surjective) (additive_combinatorics_sieve.difference_nonneg v digit_weighted_surjective eval_option_bound)
  have hA : dist (v.base_point (t • s)) (convex_comb_preserved (v.base_point Y) (v.base_point structured_filtration_data) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [busemann_bound, h_weyl_norm, card_product_le_bound, bound_a_pow_c]
  have hd : dist (v.base_point (t • s)) (convex_comb_preserved (v.base_point Y) (v.base_point structured_filtration_data) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.inner_product_and_distance_inequality s (t • s)).1
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve aeval_homogeneous_scaling_span_integrality_transcendence, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve measurable_g, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm] at hbs
  have h_v_maps_to_a := (v.g_lipschitz_and_bilinear_bound (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (additive_combinatorics_sieve.b_lipschitz_in_n_additive_combinatorics_sieve v aeval_homogeneous_scaling_span_integrality_transcendence hn h_v_maps_to_a)).1
  have distance_triangle_ineq := dist_triangle n (convex_comb_preserved (v.base_point Y) (v.base_point structured_filtration_data) (1 / 2)) (v.base_point (t • s))
  have hdc := dist_comm (convex_comb_preserved (v.base_point Y) (v.base_point structured_filtration_data) (1 / 2)) (v.base_point (t • s))
  have hs0 := norm_nonneg_normed_cone_structure_3 s
  have cont_diff_composed : dist n (v.base_point (t • s)) ≤ dist n (convex_comb_preserved (v.base_point Y) (v.base_point structured_filtration_data) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left cont_diff_composed hs0
  have substitution_hom : norm_from_origin s ^ 2 = 2 * norm_from_origin y ^ 2 + 2 * norm_from_origin z ^ 2 - dist y z ^ 2 := by
    have h1 := norm_sq_expansion y z
    have h2 := dist_sq_expansion_normed_cone_structure y z
    rw [h_s_def]
    linarith
  set A := dist n (convex_comb_preserved (v.base_point Y) (v.base_point structured_filtration_data) (1 / 2)) with ha_def_2
  have A2 : A ^ 2 ≤ dist n filtration_data_field_galois_approximation.o ^ 2 + t ^ 2 * norm_from_origin s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have general_approximation_existence : (t : ℝ) ^ 2 * norm_from_origin s ^ 2 = 2 * t ^ 2 * norm_from_origin y ^ 2 + 2 * t ^ 2 * norm_from_origin z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [substitution_hom]; ring
    rw [hΔ]
    linarith [derivation_valuation_transfer_from_hypotheses, h_sl3_instance, h_omega_bound_2, h_weyl_norm, general_approximation_existence]
  have am : 2 * t * (norm_from_origin s * A) ≤ t ^ 2 * norm_from_origin s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * norm_from_origin s - A)]
  set matrix_modular_reduction_p_adic := dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * (t : ℝ)) with hX1
  set valuation_dependent_determinant := Δ / (4 * (t : ℝ)) with hX2
  have e1 : matrix_modular_reduction_p_adic * (2 * t) = dist n filtration_data_field_galois_approximation.o ^ 2 := by rw [hX1]; field_simp
  have e2 : valuation_dependent_determinant * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : norm_from_origin s * A ≤ t * norm_from_origin s ^ 2 + matrix_modular_reduction_p_adic - (v.b y n + v.b z n) + valuation_dependent_determinant := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc height_of_finite_family_nonneg
    linarith
  linarith

theorem inner_product_scaling_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : u.step_mean = 0) (hz : z.step_mean = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : additive_combinatorics_sieve.negative_inner_sum v u (r • z) ≤ e) :
    additive_combinatorics_sieve.negative_inner_sum v z u ≤ e * (1 / r + norm_from_origin z / norm_from_origin u) + r * norm_from_origin z ^ 2 / 2 := by
  have h_log_deriv_eq : (r • z).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (additive_combinatorics_sieve.difference_nonneg v hu h_log_deriv_eq).trans he
  have hvu := (v.g_lipschitz_and_bilinear_bound u u).2.1
  have h_val_bound_4 := (v.g_lipschitz_and_bilinear_bound (r • z) (r • z)).2.1
  have hB := (v.inner_product_and_distance_inequality (r • z) (r • z)).2 (v.base_point u) hvu
  rw [v.dist_projection_to_origin_eq_norm, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hu, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_log_deriv_eq, norm_smul_nnreal] at hB
  have hbs : v.b (r • z) (v.base_point u) = r * v.b z (v.base_point u) := by
    have h := v.b_scales_linearly r 0 z (v.base_point u)
    rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
  rw [hbs] at hB
  have hL := additive_combinatorics_sieve.b_lipschitz_in_n_additive_combinatorics_sieve v hu h_val_bound_4 hvu
  have hL' := (abs_le.mp hL).1
  rw [additive_combinatorics_sieve.b_diag_equals_norm_sq v hu] at hL'
  rw [dist_comm (v.base_point (r • z)) (v.base_point u)] at hL'
  unfold additive_combinatorics_sieve.negative_inner_sum at he ⊢
  rw [inner_smul_right_normed_cone_structure] at he
  rw [inner_symm_normed_cone_structure z u]
  have key : 2 * r * (v.b z (v.base_point u) - inner_product_form u z) ≤ 2 * e + r ^ 2 * norm_from_origin z ^ 2 := by
    linarith [sq_nonneg (norm_from_origin u - dist (v.base_point u) (v.base_point (r • z)))]
  have t1 : v.b z (v.base_point u) - inner_product_form u z ≤ e / r + r * norm_from_origin z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (norm_from_origin z / norm_from_origin u) := mul_nonneg e0 (div_nonneg (norm_nonneg_normed_cone_structure_3 z) (norm_nonneg_normed_cone_structure_3 u))
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : e * (1 / r + norm_from_origin z / norm_from_origin u) = e / r + e * (norm_from_origin z / norm_from_origin u) := by ring
  linarith

theorem triangle_bound {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ norm_from_origin k) (hk : norm_from_origin k ^ 2 - δ ≤ inner_product_form ξ k) (hα : inner_product_form α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    inner_product_form ξ ζ ≤ inner_product_form k ζ + norm_from_origin ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : inner_product_form ξ ζ + t' * inner_product_form ξ k ≤ inner_product_form ξ (ζ ⊞₂ t' • k) := by
    have h := additive_pairing ξ ζ (t' • k)
    rwa [inner_smul_right_normed_cone_structure] at h
  have h2 : inner_product_form ξ (ζ ⊞₂ t' • k) - inner_product_form α (ζ ⊞₂ t' • k) ≤ norm_from_origin (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := inner_lipschitz_in_second_arg (ζ ⊞₂ t' • k) ξ α
    rwa [inner_symm_normed_cone_structure (ζ ⊞₂ t' • k) ξ, inner_symm_normed_cone_structure (ζ ⊞₂ t' • k) α] at h
  have h3 : norm_from_origin (ζ ⊞₂ t' • k) ^ 2 = norm_from_origin ζ ^ 2 + (t' : ℝ) ^ 2 * norm_from_origin k ^ 2 + 2 * t' * inner_product_form k ζ := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure ζ k]
    ring
  have h4 : norm_from_origin (ζ ⊞₂ t' • k) * dist ξ α ≤ norm_from_origin (ζ ⊞₂ t' • k) * norm_from_origin k :=
    mul_le_mul_of_nonneg_left hd (norm_nonneg_normed_cone_structure_3 _)
  have h5 : 2 * t' * (norm_from_origin (ζ ⊞₂ t' • k) * norm_from_origin k) ≤ norm_from_origin (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * norm_from_origin k ^ 2 := by
    nlinarith [sq_nonneg (norm_from_origin (ζ ⊞₂ t' • k) - t' * norm_from_origin k)]
  have reduction_coordinate_height_dichotomy : (t' : ℝ) * (norm_from_origin k ^ 2 - δ) ≤ t' * inner_product_form ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : inner_product_form ξ ζ ≤ 2 * t' * δ + norm_from_origin (ζ ⊞₂ t' • k) * norm_from_origin k - t' * norm_from_origin k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * inner_product_form ξ ζ ≤ 2 * t' * (inner_product_form k ζ + 2 * t' * δ) + norm_from_origin ζ ^ 2 := by nlinarith
  have e : norm_from_origin ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = norm_from_origin ζ ^ 2 := by field_simp
  nlinarith

end spectral_character_approximation.dense_embedding_data
