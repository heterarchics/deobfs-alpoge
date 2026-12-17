import Proofs.adic_approximation_equivalence
import Proofs.bounded_field_degree_2
import Proofs.bounded_power_coset_transfer
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p N : ℕ} {a b t t' κ γ : sq_matrix D.n (contraction_like_map p)} [Fact p.Prime] {C : D.galois_descent_data_approximation_admissibility}
variable {e : p_adic_data_structure D C p} {P Q P' Q' : triplet_structure e}
namespace hensel_lift_structure
variable (k : hensel_lift_structure e)
include k
end hensel_lift_structure
variable (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property) (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) (approximation_main_estimate : auxiliary_field_reduction) (red : equivalence_relation_and_approximation) (property_one_from_group_and_function : frobenius_power_compatibility)
include ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function
abbrev F_j_maps_into_G (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem main_existence_with_exponent_bound (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C) (s : Top.is_zero_or_monomial D) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds C).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds g))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 12) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p),
    e.tolocal_data_structure_weight_decomposition_proximity = g → c < p → ∀ n₀ M N, polynomially_bounded_polynomial_bounded_homomorphism e n₀ M N ((M * N * p) ^ F_j_maps_into_G (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g s
  obtain ⟨N₀, -, fintype_index⟩ := existence_bounded_power_and_coset matrix_block_embedding trace_norm_lt_one_implies_x_small g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card small_power_threshold h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold F_j_maps_into_G at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := red p e eg (by omega)
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega) 1
  rw [pow_one] at property_one_from_group_and_function
  have k : hensel_lift_structure e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (minimum_exponential_sum_implies_zero_derivative _ _ _ _ a).2.2.1,
    fun a => (property_one_from_group_and_function _).1 _ _ _ a, fun a b => (((property_one_from_group_and_function _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := reduction_type_nonempty p
  obtain ⟨-, cl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := fintype_index p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have triangular_action_conditions := (h i₀ m₀).2.2.2.2.1
  have h_height_growth := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ transfer_structure_congruence D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ transfer_structure_congruence D p, (a i)⁻¹ * t * a i ∈ transfer_structure_congruence D p := fun i t m => target_set_mul_closed (target_set_mul_closed (inverse_in_units_set h3 (ga i)).2 m) (ga i)
  choose Q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure using fun i : S => k.norm (ga i) small_power_threshold (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 c0_prime_bound n0_times_c0_cubed_bound using fun i : S => k.group_action_fixes_z (pm_identity i) (ev_negation_identity i) (gc i _ h_height_growth) (four_arg_typed_product i) (power_factorial_in_level_set h3 (gc i _ h_height_growth) fun j => by
    rw [conjugate_power_identity_adic_approximation_submonoids (right_inverse_in_units_set h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at n0_times_c0_cubed_bound
  obtain ⟨R, bad_reduction_condition, galois_root_adjoin⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have f_i_nonzero : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ f_i_nonzero (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ f_i_nonzero (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ unit_approximation_set D p 3, approximable_by_witness (Q i) ((Q j).mul_preservation κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, galois_root_adjoin _ (n0_times_c0_cubed_bound i j)⟩), fun i j c => k.exists_related_via_kappa (ev_negation_identity i) (ev_negation_identity j) ((e.M_of.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (reindex_eq_standard _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [c0_prime_bound] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ matrix_right_inverse matrix_left_inverse using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos triangular_action_conditions 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨obtain_pair, hκ⟩ := zmod_char_group_homomorphism D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_left_kernel_2, hγ⟩ := zmod_char_group_homomorphism D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_convergence_2, hθ⟩ := zmod_char_group_homomorphism D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, obtain_pair (κ i),
      h_left_kernel_2 ((n₀ : contraction_like_map p) • ((a i)⁻¹ * γ * a i)), h_convergence_2 ((N : contraction_like_map p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have block_matrix_type := Nat.le_of_dvd lv.1 lv.2.1
    have w_of_EE_identity : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 triangular_action_conditions)
    have w_of_WEx_identity : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have W_cubed_zero := (Nat.mul_le_mul_right (N ^ 2) block_matrix_type).trans w_of_WEx_identity
    have W_Ex_zero_if_EE_eigen := bad_reduction_condition.trans (Nat.pow_le_pow_left w_of_EE_identity f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card w_of_EE_identity w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen
    refine lt_of_le_of_lt ?_ card
    have h_val_eq_max : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have extended_weight_root_height_bounds_3 := (Nat.mul_le_mul w_of_WEx_identity (h_val_eq_max (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have weight_two_lt_one_implies_seven_and_six_seven := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_val_eq_max _) (Nat.pow_le_pow_left W_Ex_zero_if_EE_eigen _)) (Nat.mul_le_mul (weight_two_lt_one_implies_seven_and_six_seven _ _ extended_weight_root_height_bounds_3) (Nat.mul_le_mul
      (weight_two_lt_one_implies_seven_and_six_seven _ _ (h_val_eq_max _)) (Nat.mul_le_mul (weight_two_lt_one_implies_seven_and_six_seven _ _ W_cubed_zero) (h_val_eq_max _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := E
  have v := mem_via_pairing h3 (membership_divisibility_monotone (one_dvd _) (matrix_right_inverse i)) (membership_divisibility_monotone (one_dvd _) (matrix_right_inverse j)) (hκ _ _ (integral_iff_unit_everywhere.2 fun _ => modular_set_implies_condition (matrix_right_inverse i))
    (integral_iff_unit_everywhere.2 fun _ => modular_set_implies_condition (matrix_right_inverse j)) e2)
  have r := k.hk (inverse_in_units_set h3 (matrix_right_inverse j).1).2 (k.trans (k.symm (matrix_left_inverse i)) (e1 ▸ matrix_left_inverse j))
  rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, right_inverse_in_units_set h3 (matrix_right_inverse j).1, one_p_adic_valuation_galois_2_2] at r
  have v' := membership_divisibility_monotone ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := existence_of_transformed_point h3 (pm_identity i)
  obtain ⟨B, fb, -⟩ := existence_of_transformed_point h3 (pm_identity j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, D4_vec_mul_injective⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, membership_divisibility_monotone ((dvd_mul_right _ _).mul_right _) v, ?_, k.conjugate_sandwich_eq_id (ga i) (ga j) (k.special_perm_commutes_with_product (gc i _ h_height_growth)
    (gc j _ h_height_growth) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 g_inverse_lipschitz.symm) (membership_divisibility_monotone (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (four_arg_typed_product i _ fa) (four_arg_typed_product j _ fb)
    (k.relation_transitive_kappa_relation_properties r (fa.mul_preservation _) fb)), k.conjugate_sandwich_eq_id (ga i) (ga j) (k.special_perm_commutes_with_product (gc i _ small_power_threshold) (gc j _ small_power_threshold) d2 D4_vec_mul_injective (hθ _ _ D4_vec_mul_injective.2.2.1 d2.2.2.1 eventually_property_c_at_top.symm) v' r
    (field_extension_rational_function_closure i) (field_extension_rational_function_closure j) r), ?_⟩
  · have := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ _ (mem_set_implies_property h3 (target_set_mul_closed (ga i) (matrix_right_inverse i).1)) (mem_set_implies_property h3 (target_set_mul_closed (ga j) (matrix_right_inverse j).1)) bounded_height_and_index_main_implication
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (eigenvalue_set_characterization h3 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small (approximation_main_estimate D _ s g.tower_one_lower_bound).1 e q).2 ⟨target_set_mul_closed (target_set_mul_closed (ga i) v.1) (inverse_in_units_set h3 (ga j)).2, this⟩
  · have := k.hk (inverse_in_units_set h3 (ga j)).2 (rel_implies ((q_bracket_bound i).mul_preservation _) (q_bracket_bound j) r)
    rwa [mul_p_adic_valuation_galois_2_5 (P j), right_inverse_in_units_set h3 (ga j), one_p_adic_valuation_galois_2_2, mul_p_adic_valuation_galois_2_5 (P i), mul_p_adic_valuation_galois_2_5] at this
theorem property_p13_commutor_holds_adic_approximation_submonoids : property_p13_commutor := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := main_existence_with_exponent_bound ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem uniform_bound_with_exponent_c (n₀ : ℕ) : tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 13)) (Sₜ := fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n₀) fun {_ _ p _} e c => ∀ M N, polynomially_bounded_polynomial_bounded_homomorphism e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := main_existence_with_exponent_bound ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function D C g s
  have := fast_growing_bounds_algebraic.Y.shift_le_x.relation_monotone_zero_level hF
  ⟨c + 1 + F_j_maps_into_G (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) hasDerivAt_product_scaled.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem commutator_finding_property_holds_adic_approximation_submonoids : commutator_finding_property := fun D C g s => (uniform_bound_with_exponent_c ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function 1 D C g s).compose_bounded_search_witness fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, conjugate_power_preserves_property v, w⟩⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
