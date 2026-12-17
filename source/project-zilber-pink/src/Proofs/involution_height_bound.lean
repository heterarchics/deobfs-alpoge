import Proofs.quadratic_form_pow_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
variable {D : data_bundle_almost_complex_lattice_automorphic} {T C : ℕ} {x y h : vec_2 D.n ℝ} {t : sq_matrix D.n ℚ}

theorem fixed_vector_action (c : 3 ≤ C) (s : pure_shimura_bounds_composite_structure D T C y x h) (a : N.is_good_transform D (over_morphism_component_properties t)) (d : denominators_bounded_by T t) (e : over_morphism_component_properties t *ᵥ y = y) : over_morphism_component_properties t *ᵥ h = h := by
  obtain ⟨q, q0, q_bracket_bound, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := existence_of_approximating_polynomial s
  have S' := map_submodule_by_linear S B.1 (lie_self h)
  refine S'.span_implies (t := (over_morphism_component_properties t).mulVecLin) (group_action_surjective a) (group_action_preserves_bracket a) (fun v => (group_action_commutes_with_cross_product a _ v).symm.trans (congrArg (witt_vector_twist D · _) e))
    fun i j l => by_contra fun z => ?_
  have matrix_right_inverse := (for_rationals (bilinear_form_on_lattice_is_integer (basis_vector_in_lattice (P := P) j) (scaled_rational_matrix_maps_lattice_into_lattice d (basis_vector_in_lattice (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.real_inner_product_compatibility _ _)
  have matrix_left_inverse := quadratic_form_invariance_under_group a (witt_index_inl D h x) (fin2_to_int_embedding P i) (fin2_to_int_embedding P i)
  have unit_shift_lemma := fun i => (inverse_shift_cancels S (some i) (basis_element_in_filtered_submodule i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.z_in_odd_power_span (some i)
  have pair_four_eq_neg_2 := S.val_power_bound (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast q_bracket_bound
  have K_difference_in_span : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at matrix_left_inverse
  rw [quadratic_form_scalar_homogeneity_filtration_weight_decomposition, matrix_left_inverse] at matrix_right_inverse
  replace matrix_right_inverse := matrix_right_inverse.trans (mul_le_mul (unit_shift_lemma j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (unit_shift_lemma i) (S'.C.twisted_form_nonneg _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.twisted_form_nonneg _)) (by positivity))
  have bounded_isotropic_set_cardinality := ((mul_le_mul_of_nonneg_right matrix_right_inverse (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) K_difference_in_span 2)
  nlinarith

theorem main_result_unnamed : invariance_under_involution := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => fixed_vector_action c s a.1⟩

theorem conjugate_sandwich_eq_id (h x : vec_2 D.n ℝ) : witt_index_inl D (-h) (witt_index_inl D h x) = x := by simpa only [neg_neg] using (D_satisfies_property_2 D).inv (-h) x

theorem fixed_point_of_group_action_preserved {g : sq_matrix D.n ℝ} (a : N.is_good_transform D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ witt_index_inl D h y = witt_index_inl D h y :=
  (D_satisfies_property_2 D).star_preserves_lie_bracket h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [group_action_preserves_bracket a, e, m]) y k

theorem integer_poly_predicate_monotone (s : pure_shimura_bounds_composite_structure D T C y x h) {Z : ℕ} (k : section_data D Z y) (v : vec_2 D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := existence_of_approximating_polynomial s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine quadratic_form_reverse_bound S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have matrix_right_inverse := (integer_bound_lower_bound k (basis_vector_in_lattice i) ((fin2_to_int_embedding P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((inverse_shift_cancels S (some i) (basis_element_in_filtered_submodule i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at matrix_right_inverse
  linarith

theorem decomposition_implies_height_bound (u : decomposition_existence_matrix_determinant_diophantine_approximation) : h_evaluation_property := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, q_bracket_bound, bounded_of_succ⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (rational_point_implies_lattice_condition a).1
  have e := fixed_vector_action le_rfl S r ⟨q, q0, by omega, bounded_of_succ⟩ m.2
  obtain ⟨P, b, ψ, -, K, eval_mv_poly_map⟩ := existence_of_approximating_polynomial S
  refine ⟨x, ⟨K.1, ?_⟩, K.perturbed_point (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := fixed_point_of_group_action_preserved (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [eval_mv_poly_map, conjugate_sandwich_eq_id] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have sum_bounded_by_next_growth : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have matrix_right_inverse := (integer_poly_predicate_monotone S k y).trans (product_le_pow_sum Y (product_le_pow_sum Y (i := 1) (by rw [pow_one]; linarith) sum_bounded_by_next_growth T.cast_nonneg)
    ((quadratic_form_bound_on_lattice (X_mem_domain_of_L m.1)).trans (nat_le_pow_main_reduction_assembly l Y)) ((matrix_entry_bound_conjTranspose m.1).twisted_form_nonneg _))
  have matrix_left_inverse := sum_le_pow_succ Y matrix_right_inverse (((quadratic_form_bound_on_lattice (X_mem_domain_of_L K.1)).trans (nat_le_pow_main_reduction_assembly l Y)).trans (computable_pred_nat_le_computable_function_closure_5 Y (by omega)))
  rw [coercion_difference, quadratic_form_equals_bilinear]
  linarith [sum_le_pow_succ Y matrix_left_inverse matrix_left_inverse, (matrix_entry_bound_conjTranspose K.1).f_subadditivity_property y x]

theorem main_height_implication_unconditional : h_main_hypothesis_b := fun _ u _ => decomposition_implies_height_bound u

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
