module

public import Proofs.index_pair_compatibility
public import Proofs.fiber_independence_option_sum
public import Proofs.independence_inequality_bound
public import Proofs.energy_residual_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.reduction_distance_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distance_monotone_under_map (E : main_structure_spectral_character_approximation L) (x y : E.w.W.M.F) : inner_product_form x y ≤ inner_product_form (E.S.residual_map x) (E.S.residual_map y) := by
  have h1 := dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S x
  have h2 := dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S y
  have h3 := dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S x y
  have h4 : 0 ≤ dist (E.S.residual_map x) (E.S.residual_map y) := dist_nonneg
  have h5 : dist (E.S.residual_map x) (E.S.residual_map y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (norm_from_origin x ^ 2 + norm_from_origin y ^ 2 - dist x y ^ 2) / 2 ≤
    (norm_from_origin (E.S.residual_map x) ^ 2 + norm_from_origin (E.S.residual_map y) ^ 2 - dist (E.S.residual_map x) (E.S.residual_map y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem dist_le_of_sq_le_approximation_extension_fiber_decomposition {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem error_bound_polynomial_inequality {Z u eT : ℝ} (κ k : ℕ) (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have jac_det_field : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ jac_det_field
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have surj_witness_2 : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← surj_witness_2, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have h_mem_z : Z * u ≤ w := by
    rw [← surj_witness_2]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ jac_det_field (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have h_u_le_pow13 : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have h_nk_plus_k_bound : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [h_nk_plus_k_bound]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem main_approximation_error_bound_approximation_extension_fiber_decomposition (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → diophantine_approximation_triple E m r₁ r₂ F F' → valuation_transfer_main E m r₁ r₂ t q → E.family_independence X →
      E.pairwise_inner_product F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.pairwise_inner_product F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := main_inequality_under_independence.main_inequality_bound_under_independence (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) κ
  obtain ⟨c₃, h₃⟩ := main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, witt_map_eq, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, uniform_random_variable (X z) := option_indexed_independence_and_orthogonality.value_independence hX
  have param_size_bounds : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have param_size_bounds_4 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have to_witness : ∀ {a : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h4⟩
  have apply_satisfies : ∀ {a : bounded_measurable_function L} (z : Option ι), E.parameter_size_constraints_complexity_degree_bounds m a (q z) → is_nonpositive_on_special_set (E.ℛ.sieve_map_definition a (q z) (X z)) := by
    intro a z h
    have ht' := to_witness h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.apply_satisfies (X z) ht' h5 (hU z)
  have fix : ∀ {a : bounded_measurable_function L} (z : Option ι), E.parameter_size_constraints_complexity_degree_bounds m a (q z) → stabilizer_of_coloring (X z) (E.ℛ.sieve_map_definition a (q z) (X z)) := by
    intro a z h
    have ht' := to_witness h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X =
      E.ℛ.sieve_map_definition (E.mk_word (F (t none).1)) (q none) (X none) ⊞₂
        E.product_construction_diophantine_approximation_main_10 (fun i => E.mk_word (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    option_indexed_independence_and_orthogonality.option_indexed_sum_decomposition hX (fun z => E.ℛ.sieve_map_definition (E.mk_word (F (t z).1)) (q z) (X z)) (fun z => apply_satisfies z (param_size_bounds z))
      (fun z => fix z (param_size_bounds z))
  have hsB : E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X =
      E.ℛ.sieve_map_definition (E.mk_word (F' (t none).2)) (q none) (X none) ⊞₂
        E.product_construction_diophantine_approximation_main_10 (fun i => E.mk_word (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    option_indexed_independence_and_orthogonality.option_indexed_sum_decomposition hX (fun z => E.ℛ.sieve_map_definition (E.mk_word (F' (t z).2)) (q z) (X z)) (fun z => apply_satisfies z (param_size_bounds_4 z))
      (fun z => fix z (param_size_bounds_4 z))
  have one_le_I_one := option_indexed_independence_and_orthogonality.orthogonality_of_option_indexed_family hX (fun z => E.ℛ.sieve_map_definition (E.mk_word (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.sieve_map_definition (E.mk_word (F (t z).1)) (q z) (X z)) (fun z => apply_satisfies z (param_size_bounds z)) (fun z => apply_satisfies z (param_size_bounds z))
    (fun z => fix z (param_size_bounds z)) (fun z => fix z (param_size_bounds z))
  have three_le_two_pow_I_one := option_indexed_independence_and_orthogonality.orthogonality_of_option_indexed_family hX (fun z => E.ℛ.sieve_map_definition (E.mk_word (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.sieve_map_definition (E.mk_word (F' (t z).2)) (q z) (X z)) (fun z => apply_satisfies z (param_size_bounds z)) (fun z => apply_satisfies z (param_size_bounds_4 z))
    (fun z => fix z (param_size_bounds z)) (fun z => fix z (param_size_bounds_4 z))
  have one_le_Co_choice_cardinality_bounds_3 := option_indexed_independence_and_orthogonality.orthogonality_of_option_indexed_family hX (fun z => E.ℛ.sieve_map_definition (E.mk_word (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.sieve_map_definition (E.mk_word (F (t z).1)) (q z) (X z)) (fun z => apply_satisfies z (param_size_bounds_4 z)) (fun z => apply_satisfies z (param_size_bounds z))
    (fun z => fix z (param_size_bounds_4 z)) (fun z => fix z (param_size_bounds z))
  have k_times_Co_le := option_indexed_independence_and_orthogonality.orthogonality_of_option_indexed_family hX (fun z => E.ℛ.sieve_map_definition (E.mk_word (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.sieve_map_definition (E.mk_word (F' (t z).2)) (q z) (X z)) (fun z => apply_satisfies z (param_size_bounds_4 z)) (fun z => apply_satisfies z (param_size_bounds_4 z))
    (fun z => fix z (param_size_bounds_4 z)) (fun z => fix z (param_size_bounds_4 z))
  have hermitian_matrix_eq := h₁ E h_approx_condition m (fun z => E.mk_word (F (t z).1)) q X hcard param_size_bounds hX
  have h_nonvanishing_5 := h₁ E h_approx_condition m (fun z => E.mk_word (F' (t z).2)) q X hcard param_size_bounds_4 hX
  have norm_sup := h₃ E w_unipotent m (q none) (E.mk_word (F (t none).1)) (X none) (param_size_bounds none) (hU none)
  have h_result_10 := h₂ E h_prob_indep_bound_5 m (fun z => E.mk_word (F (t z).1)) q X hcard param_size_bounds hU
  have h_applied_3 := h₂ E h_prob_indep_bound_5 m (fun z => E.mk_word (F' (t z).2)) q X hcard param_size_bounds_4 hU
  have hab := sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ (by omega : 1 ≤ E.nat_matrix_to_real) (to_witness (param_size_bounds none)) (to_witness (param_size_bounds_4 none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at h_result_10
  rw [hsB] at h_applied_3
  unfold main_structure_spectral_character_approximation.pairwise_inner_product
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.sieve_map_definition (E.mk_word (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.sieve_map_definition (E.mk_word (F' (t none).2)) (q none) (X none) with hb
  set Y := E.product_construction_diophantine_approximation_main_10 (fun i => E.mk_word (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.product_construction_diophantine_approximation_main_10 (fun i => E.mk_word (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have h_twisted_gl : inner_product_form a Y = 0 := one_le_I_one
  have h_twisted_gl_map : inner_product_form a V = 0 := three_le_two_pow_I_one
  have h_inner_zero_2 : inner_product_form b Y = 0 := one_le_Co_choice_cardinality_bounds_3
  have h_inner_prod_zero : inner_product_form b V = 0 := k_times_Co_le
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ E.Z := E.lower_bound_z
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have decode_ne_c : inner_product_form (E.S.residual_map a) (E.S.residual_map Y) ≤ u ^ 2 := hu2 ▸ hermitian_matrix_eq
  have sum_height_bound : inner_product_form (E.S.residual_map b) (E.S.residual_map V) ≤ u ^ 2 := hu2 ▸ h_nonvanishing_5
  have dA : dist (E.S.residual_map (a ⊞₂ Y)) (E.S.residual_map a ⊞₂ E.S.residual_map Y) ≤ 2 * u := by
    apply dist_le_of_sq_le_approximation_extension_fiber_decomposition (by positivity)
    have := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S a Y
    rw [h_twisted_gl] at this
    nlinarith
  have d_a_param : dist (E.S.residual_map (b ⊞₂ V)) (E.S.residual_map b ⊞₂ E.S.residual_map V) ≤ 2 * u := by
    apply dist_le_of_sq_le_approximation_extension_fiber_decomposition (by positivity)
    have := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S b V
    rw [h_inner_prod_zero] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form a b := hab
  have norm_diff_eq : norm_from_origin a ^ 2 ≤ E.Z ^ 2 := norm_sup
  have norm_bound_18 : norm_from_origin (E.S.residual_map a) ≤ E.Z := by
    rw [dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 norm_diff_eq
  have norm_bound_17 : norm_from_origin (E.S.residual_map (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]; exact h_result_10
  have h_norm_bound_61 : norm_from_origin (E.S.residual_map (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]; exact h_applied_3
  set valuation_module := E.S.residual_map a with r_le_a_prime
  set bool_flag_fin4 := E.S.residual_map b with computable_bound_existence_established
  set root_threshold := E.S.residual_map Y with h_div_mul_cancel
  set radius_volume_bound := E.S.residual_map V with h_bound_57
  set uniformly_expressible_family := E.S.residual_map (a ⊞₂ Y) with hRA
  set existence_of_bounded_extension := E.S.residual_map (b ⊞₂ V) with h_subalgebra_le
  have h_norm_bound_6 : norm_from_origin (valuation_module ⊞₂ root_threshold) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (valuation_module ⊞₂ root_threshold) 0 ≤ dist (valuation_module ⊞₂ root_threshold) uniformly_expressible_family + dist uniformly_expressible_family 0 := dist_triangle _ _ _
    have h2 : dist (valuation_module ⊞₂ root_threshold) uniformly_expressible_family ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist uniformly_expressible_family 0 ≤ E.Z ^ (κ + 1) := norm_bound_17
    show dist (valuation_module ⊞₂ root_threshold) 0 ≤ _
    linarith
  have i_two_ge_one : inner_product_form valuation_module (bool_flag_fin4 ⊞₂ radius_volume_bound) + inner_product_form root_threshold (bool_flag_fin4 ⊞₂ radius_volume_bound) ≤ inner_product_form (valuation_module ⊞₂ root_threshold) (bool_flag_fin4 ⊞₂ radius_volume_bound) := by
    have := normed_smul_metric_space.additive_pairing (bool_flag_fin4 ⊞₂ radius_volume_bound) valuation_module root_threshold
    rwa [normed_smul_metric_space.inner_symm_normed_cone_structure (bool_flag_fin4 ⊞₂ radius_volume_bound) valuation_module, normed_smul_metric_space.inner_symm_normed_cone_structure (bool_flag_fin4 ⊞₂ radius_volume_bound) root_threshold, normed_smul_metric_space.inner_symm_normed_cone_structure (bool_flag_fin4 ⊞₂ radius_volume_bound)] at this
  have alpha_plus_three_le_two_pow_i_two := normed_smul_metric_space.additive_pairing root_threshold bool_flag_fin4 radius_volume_bound
  have index_type_d_lower_bound_one : 0 ≤ inner_product_form root_threshold bool_flag_fin4 := by
    have := distance_monotone_under_map E Y b
    rwa [normed_smul_metric_space.inner_symm_normed_cone_structure Y b, h_inner_zero_2] at this
  have k_times_index_type_d_bounded_by := normed_smul_metric_space.inner_lipschitz_in_second_arg valuation_module existence_of_bounded_extension (bool_flag_fin4 ⊞₂ radius_volume_bound)
  have choice_cubic_bound : inner_product_form a b ≤ inner_product_form valuation_module existence_of_bounded_extension := by
    have h1 := distance_monotone_under_map E a (b ⊞₂ V)
    have h2 := normed_smul_metric_space.additive_pairing a b V
    rw [h_twisted_gl_map] at h2
    linarith
  have divides_power_of_two := normed_smul_metric_space.inner_lipschitz_in_second_arg existence_of_bounded_extension (valuation_module ⊞₂ root_threshold) uniformly_expressible_family
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure existence_of_bounded_extension (valuation_module ⊞₂ root_threshold), normed_smul_metric_space.inner_symm_normed_cone_structure existence_of_bounded_extension uniformly_expressible_family] at divides_power_of_two
  have k_times_bounded_by_power_of_two := normed_smul_metric_space.inner_lipschitz_in_second_arg (valuation_module ⊞₂ root_threshold) (bool_flag_fin4 ⊞₂ radius_volume_bound) existence_of_bounded_extension
  have e1 : norm_from_origin valuation_module * dist existence_of_bounded_extension (bool_flag_fin4 ⊞₂ radius_volume_bound) ≤ E.Z * (2 * u) :=
    mul_le_mul norm_bound_18 d_a_param dist_nonneg (by linarith)
  have e2 : norm_from_origin existence_of_bounded_extension * dist (valuation_module ⊞₂ root_threshold) uniformly_expressible_family ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul h_norm_bound_61 (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : norm_from_origin (valuation_module ⊞₂ root_threshold) * dist (bool_flag_fin4 ⊞₂ radius_volume_bound) existence_of_bounded_extension ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul h_norm_bound_6 (by rw [dist_comm]; exact d_a_param) dist_nonneg (by positivity)
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.beta_T_bounds
    have analytic_approx : 1 ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
    have valuation_subring_integral : 0 < E.sc.T := by linarith
    have h_power_bound_23 : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have house_pow_le_pow_house : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := by
      rw [← pow_add]; exact pow_le_pow_right₀ analytic_approx (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) house_pow_le_pow_house) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_power_bound_23 _)
  have hB := error_bound_polynomial_inequality κ k one_point_weighted_sum_probabilistic_independence_bounds hu h_ramification_tower
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
