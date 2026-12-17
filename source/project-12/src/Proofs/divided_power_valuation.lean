import Proofs.valuation_descent_solution
import Proofs.root_power_identity

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem main_implication_2 : holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → aeval_valuation_expansion D a la → witt_congruence_pair K a (pair_lift_map (1 / 2)) →
    witt_congruence_pair K a (pair_lift_map (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, q_bracket_bound, pm_identity, ev_negation_identity⟩, k₂, x₂, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩
  haveI := hR.field_is
  obtain ⟨C, hx, hz, hp, -⟩ := hR.exists_constants_matching_data h2
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (pair_lift_map q) → valuation_lt_r K (a 1) g ≤ pair_lift_map q := fun h =>
    (h.Le_valuation_le_max_r_zero h2).trans (max_le le_rfl (function_positivity _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → pair_lift_map q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c ∧ cross_pair_norm g = ‖c‖ :=
    fun c h => ⟨unit_ball_embedding c h, unit_ball_embedding_is_integral _ _, rfl, norm_of_unit_ball_embedding _ _⟩
  have two : ((2 : unit_ball_subring_valuation_derivation_core K (a 1)) : F) = 2 := map_ofNat (unit_ball_subring_valuation_derivation_core K (a 1)).subtype 2
  have alg_closed_sqrt : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c ∧
      cross_pair_norm g = ‖c‖ ∧ cross_pair_norm (g ^ n - 2) < cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.norm_of_two_eq_half]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c ∧ cross_pair_norm (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, h_omega, hω⟩ := (element_in_image_of_embedding.unit_of_nat 2 : element_in_image_of_embedding (2 : unit_ball_subring_valuation_derivation_core K (a 1))).H_sq_root (n := 16) (by norm_num)
  have f1 : cross_pair_norm ω ^ 16 = 1 / 2 := by rw [← norm_pow_valuation_derivation_core, hω, C.norm_of_two_eq_half]
  obtain ⟨al, implies_hecke_eigenvec_and_sl2_triple_3⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have mv_poly_add_coeff : element_in_image_of_embedding al := implies_hecke_eigenvec_and_sl2_triple_3 ▸ h_omega.pow 4
  have a_le_t_minus_invR_times_J_with_Q : al ^ 4 = 2 := by rw [implies_hecke_eigenvec_and_sl2_triple_3, ← hω]; ring
  have h_param_eq : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → pair_lift_map q = cross_pair_norm (al ^ m) := fun q m e => by
    rw [implies_hecke_eigenvec_and_sl2_triple_3, ← pow_mul, norm_pow_valuation_derivation_core, sixteenth_root_power_identity (norm_nonneg_valuation_derivation_core _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using a_le_t_minus_invR_times_J_with_Q.symm)
  have valuation_subalgebra_aeval : ∀ (R : data_struct K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, a_le_t_minus_invR_times_J_with_Q, map_ofNat, (R.G w).two])
  have fr : ∀ {g : unit_ball_subring_valuation_derivation_core K (a 1)}, element_in_image_of_embedding g → cross_pair_norm (g ^ 4 - 2) < cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) → ∃ p, element_in_image_of_embedding p ∧ g = al * p ∧
      ∀ (R : data_struct K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := mv_poly_add_coeff.factor_unit_valuation_le (norm_le_of_pow_norm_le four_ne_zero ((valuation_eq_of_sub_lt h).trans (congrArg cross_pair_norm a_le_t_minus_invR_times_J_with_Q.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => data_struct.iterated_frobenius (R.G w) 2 _ 1 ?_⟩
    have := R.z ((element_in_image_of_embedding.unit_of_nat 2).valuation_lt_of_unit_mul (g := p ^ 4 - 1) ((congrArg cross_pair_norm (by linear_combination -p ^ 4 * a_le_t_minus_invR_times_J_with_Q)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, h_homogeneous_dynamics, h_mu_eq, h_mu_no_fixed, chart_existence⟩ := alg_closed_sqrt v 8 (by norm_num) v1
  replace chart_existence := valuation_eq_of_sub_lt chart_existence
  have hμ : cross_pair_norm μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← norm_pow_valuation_derivation_core, chart_existence, C.norm_of_two_eq_half]; norm_num)
  have mu_is_nonzero : μ ≠ 0 := by rintro rfl; exact (norm_pos_of_ne_zero_valuation_derivation_core C.two_nonzero).ne (by simpa [norm_of_zero_valuation_derivation_core] using chart_existence)
  rw [← h_mu_no_fixed, ← h_mu_eq, element_a2_minus_one, ← hz] at v2
  rw [← h_mu_no_fixed, ← h_mu_eq, element_a0_minus_a1, ← hx] at v3
  replace v2 : cross_pair_norm (C.z - 1 - μ * (1 + twentieth_root_of_J K (a 1))) < cross_pair_norm μ := v2.valuation_lt_r h2 (norm_pos_of_ne_zero_valuation_derivation_core mu_is_nonzero)
  replace v3 : cross_pair_norm (C.x - twentieth_root_of_J K (a 1) - μ * (1 + twentieth_root_of_J K (a 1))) < cross_pair_norm μ := v3.valuation_lt_r h2 (norm_pos_of_ne_zero_valuation_derivation_core mu_is_nonzero)
  have m1 : cross_pair_norm (C.z - 1) ≤ cross_pair_norm μ := (congrArg cross_pair_norm (by ring)).trans_le (valuation_add_le_max_valuation_derivation_core_2 v2.le (valuation_mul_le_left μ (1 + twentieth_root_of_J K (a 1))))
  have max_val_second_pair : cross_pair_norm (C.x - twentieth_root_of_J K (a 1)) ≤ cross_pair_norm μ := (congrArg cross_pair_norm (by ring)).trans_le (valuation_add_le_max_valuation_derivation_core_2 v3.le (valuation_mul_le_left μ (1 + twentieth_root_of_J K (a 1))))
  have implication_chain_2 : cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) < cross_pair_norm (μ ^ 4) := chart_existence.symm.trans_lt ((congrArg cross_pair_norm (by ring)).trans_lt
    ((h_homogeneous_dynamics.pow 4).lower_tail_sup (pow_ne_zero 4 mu_is_nonzero) ((valuation_mul_le_left μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.index_shift_fn h_homogeneous_dynamics implication_chain_2.le m1 max_val_second_pair
  have hφ : cross_pair_norm (φ ^ 4) < 1 := (square_order_strict_monotone (g := 1) (by
    rw [one_pow, norm_of_one, ← pow_mul]; exact (h_homogeneous_dynamics.pow 4).valuation_lt_of_unit_mul ((congrArg cross_pair_norm N.two.symm).trans_lt implication_chain_2))).trans_eq norm_of_one
  have rho_x_equals_T : ∀ (R : data_struct K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (max_val_second_pair.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have rho_z_equals_one : ∀ (R : data_struct K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : data_struct K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := valuation_structure_valuation_derivation_core.zero' (R.theta_diff_in_valuation_subring w) hy ((valuation_structure_valuation_derivation_core.H.case_analysis_map hx).mul (valuation_structure_valuation_derivation_core.H.twentieth_root_of_J.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 product_le_exponential).resolve_right (pow_ne_zero n (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring w))), g23_has_valuation_one⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have noetherian_implies_factorization_opaque : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (ratio_coefficient_in_image R₀ ![twentieth_root_of_J K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (valuation_lt_r K (a 1)) ?_).trans_le (valuation_sub_le_valuation_derivation_core (norm_le_one_valuation_derivation_core (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, obtain_pair_2, matrix_property, -⟩ := lift k (noetherian_implies_factorization_opaque 0)
  obtain ⟨κ', h_lift, h_lift_exists, -⟩ := lift k' (noetherian_implies_factorization_opaque 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, moment_generating_function, -⟩ := lift j (by
    have product_le_exponential := valuation_sub_le_valuation_derivation_core (norm_le_one_valuation_derivation_core C.p) (hj.trans (l1 _ (by norm_num)))
    have card_le_two_pow_threshold : valuation_lt_r K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg cross_pair_norm (mul_one (C.x * C.z)).symm).trans (C.unit_mul_preserves_order fun R v => by
      rw [map_mul, rho_x_equals_T, rho_z_equals_one, mul_one]; exact valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v))).trans norm_of_one
    rwa [sub_sub_cancel, mul_assoc, embed_equivariant, card_le_two_pow_threshold, mul_one] at product_le_exponential)
  rw [← matrix_property, ← h_lift_exists] at hβ
  rw [← moment_generating_function] at hj
  have product_bound_cubic := C.combined_valuation_bound_multi_function_approximation multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 obtain_pair_2 h_lift hβ hj
  rw [h_param_eq (13 / 4) 13 (by norm_num)] at product_bound_cubic
  replace hj : cross_pair_norm (C.p - j₀ * C.x * C.z) < cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) := (hj.trans_eq (h_param_eq _ 6 (by norm_num))).trans_lt
    ((congrArg cross_pair_norm (by linear_combination al ^ 2 * a_le_t_minus_invR_times_J_with_Q)).trans_lt ((element_in_image_of_embedding.unit_of_nat 2).lower_tail_sup (g := al * al) C.two_nonzero
      ((R₀.ker _).2 fun w => by rw [map_mul, valuation_subalgebra_aeval, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ q_bracket_bound
  obtain ⟨K₂, matrix_divisibility_implies_subspace_preservation, e2, primrec_snd_unpair⟩ := un k₂ four_arg_typed_product
  obtain ⟨X₁, four_element_fin_vector, ratio_bilinear_derivation_difference, -, witt_vector_generator_root_height_bounds_3_2⟩ := alg_closed_sqrt x₁ 4 (by norm_num) pm_identity
  obtain ⟨X₂, shifted_cl_index, bounded_rational_projection_from_linear_map, -, u4⟩ := alg_closed_sqrt x₂ 4 (by norm_num) field_extension_rational_function_closure
  obtain ⟨p, cp, rfl, rho_p_equals_T⟩ := fr four_element_fin_vector witt_vector_generator_root_height_bounds_3_2
  obtain ⟨q, int_to_rat_coe, rfl, linear_map_precompose_q⟩ := fr shifted_cl_index u4
  rw [← hx, ← hz, ← e1, ← ratio_bilinear_derivation_difference] at ev_negation_identity
  rw [← hx, ← hz, ← e2, ← bounded_rational_projection_from_linear_map] at pointwise_has_witness
  replace ev_negation_identity : cross_pair_norm (C.x ^ 2 + K₁ * twentieth_root_of_J K (a 1) ^ 2 - al * p * C.z) ≤ cross_pair_norm (al ^ 2) :=
    (le ev_negation_identity).trans_eq (h_param_eq _ 2 (by norm_num))
  replace pointwise_has_witness : cross_pair_norm (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * twentieth_root_of_J K (a 1))) ≤ cross_pair_norm (al ^ 2) :=
    (le pointwise_has_witness).trans_eq (h_param_eq _ 2 (by norm_num))
  obtain ⟨r, hr, -, full_step_window_sub⟩ := (mv_poly_add_coeff.pow 2).factor_unit_valuation_le ev_negation_identity
  obtain ⟨s', hs', -, log2_color_count⟩ := (mv_poly_add_coeff.pow 2).factor_unit_valuation_le pointwise_has_witness
  replace full_step_window_sub := full_step_window_sub 2 (by gg)
  replace log2_color_count := log2_color_count 2 (by gg)
  obtain ⟨d1, d2, rank_K_K_reaches_class_zero, rank_complex_over_real_reaches_class_zero, -, -, one_le_I1⟩ := C.two_function_approximation (f := twentieth_root_of_J K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, rho_z_equals_one, mul_one] at e)) full_step_window_sub
  obtain ⟨d3, two_le_W3_two_pow_2, nat_mul_ceil_div_inequality, h_approx_bound_7, -, -, three_le_two_pow_I1⟩ := C.two_function_approximation (f := 1) (f' := C.x * twentieth_root_of_J K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, rho_x_equals_T] at e; linear_combination e)).symm) log2_color_count
  have r1 : ∀ {g : unit_ball_subring_valuation_derivation_core K (a 1)} (d : unit_ball_subring_valuation_derivation_core K (a 1)), cross_pair_norm (g - 1) < 1 → ∀ (R : data_struct K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [valuation_subalgebra_aeval]; linear_combination this
  have r2 : ∀ {g : unit_ball_subring_valuation_derivation_core K (a 1)} (d : unit_ball_subring_valuation_derivation_core K (a 1)), (∀ (R : data_struct K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : data_struct K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, valuation_subalgebra_aeval, zero_mul, add_zero]
  have h7 := hs.valuation_lt_r h2 one_pos
  have M : descent_data_structure_valuation_derivation_core_3 C al (p + al * d2) (q + al * two_le_W3_two_pow_2) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * twentieth_root_of_J K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + two_le_W3_two_pow_2 * (C.x * twentieth_root_of_J K (a 1)))) j₀ :=
    ⟨mv_poly_add_coeff, by cn, by cn, by cn, by cn, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, a_le_t_minus_invR_times_J_with_Q, fun R w => ⟨r2 _ rho_p_equals_T R w, r2 _ linear_map_precompose_q R w, r1 _ u1 R w, r1 _ primrec_snd_unpair R w, (by
      have g23_has_valuation_one := R.z (hj.trans (by rw [C.norm_of_two_eq_half]; norm_num)) w
      have product_le_exponential := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g23_has_valuation_one product_le_exponential
      rw [rho_x_equals_T, rho_z_equals_one] at g23_has_valuation_one product_le_exponential
      exact mul_right_cancel₀ (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring w)) (by linear_combination product_le_exponential - g23_has_valuation_one)), rho_x_equals_T R w, rho_z_equals_one R w, valuation_subalgebra_aeval R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', product_bound_cubic.1, product_bound_cubic.2,
    fun L π S y₀ y₁ hL dynamical_system hπ permuted_u_nonzero g1 e => by
      have gp := C.gp
      refine C.shift_join L μ π _ (j₀ * y₀ - twentieth_root_of_J K (a 1) * C.p) (j₀ * y₁ + C.p) hL dynamical_system implication_chain_2.le m1 max_val_second_pair
        (((element_in_image_of_embedding.unit_of_nat 2).lower_tail_sup C.two_nonzero ((congrArg cross_pair_norm (pow_two μ)).trans_lt ((valuation_mul_le_left _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg cross_pair_norm (by rw [e]; ring)).trans_le (N.valuation_bound_estimate_discriminant_solution_decomposition j₀)).trans_lt
        ((max_lt (((h_homogeneous_dynamics.pow 8).lower_tail_sup (pow_ne_zero 8 mu_is_nonzero) hφ).trans_eq chart_existence) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (approximation_norm_nonneg _) two_ne_zero).1 (by rw [← valuation_pow_eq_pow_valuation_derivation_core]; simpa using ad h7.le valuation_t_le_one)⟩, h7⟩,
    one_le_I1, three_le_two_pow_I1⟩
  have fin : ∀ {k p x y z r : unit_ball_subring_valuation_derivation_core K (a 1)}, element_in_image_of_embedding k → element_in_image_of_embedding p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → cross_pair_norm r ≤ cross_pair_norm (al ^ 5) → gowers_sphere_energy_bounds K (a 1) (x : F) y z (pair_lift_map (7 / 4)) := by
    rintro k p x y z r ⟨k₀, eval2_hom_from_base⟩ cp g23_has_valuation_one product_le_exponential e card_le_two_pow_threshold
    obtain ⟨c, e_map_i_idempotent⟩ := mv_poly_add_coeff.mul cp
    refine ⟨k₀, c, ?_, ?_, Le_implies_valuation_le ?_⟩
    · rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_one, ← eval2_hom_from_base]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, g23_has_valuation_one, map_one, sub_self]
    · rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_pow, map_ofNat, ← e_map_i_idempotent, ← two, ← C.norm_of_two_eq_half]
      exact (congrArg cross_pair_norm (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * a_le_t_minus_invR_times_J_with_Q)).trans_lt
        ((element_in_image_of_embedding.unit_of_nat 2).lower_tail_sup C.two_nonzero ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, product_le_exponential, map_one, one_pow, sub_self]))
    · rw [← eval2_hom_from_base, ← e_map_i_idempotent, h_param_eq _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (mv_poly_add_coeff.pow 2).valuation_mul_nonneg]
      exact ((congrArg cross_pair_norm e).trans ((mv_poly_add_coeff.pow 2).valuation_mul_nonneg r)).trans_le (mul_le_mul_of_nonneg_left card_le_two_pow_threshold (norm_nonneg_valuation_derivation_core _))
  rw [witt_congruence_pair, ← hx, ← hz]
  exact ⟨fin M.pair_eliminate M.cp (r1 _ u1 R₀) (r2 _ rho_p_equals_T R₀) M.ha M.linear_2.1, fin (x := C.z) (y := 1) (z := C.x * twentieth_root_of_J K (a 1)) M.cl M.int_to_rat_coe
    (r1 _ primrec_snd_unpair R₀) (r2 _ linear_map_precompose_q R₀) (by linear_combination M.hc) M.linear_2.2⟩

theorem divided_power_structure_established : single_map_equivalence_data := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), main_implication_2 K F D a la h2 h c n⟩
theorem radius_propagation_to_seventyfour_valuation_derivation_core_2 : diophantine_height_bounds := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold⟩ =>
  main_implication_2 K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', g23_has_valuation_one, product_le_exponential, fun w hw c hc => card_le_two_pow_threshold w hw c (hr.le.trans hc)⟩

end bounded_height_framework.valuation_derivation_core
