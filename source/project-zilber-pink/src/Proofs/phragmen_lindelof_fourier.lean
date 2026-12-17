import Proofs.spectral_decay_bound
import Proofs.growth_bound_predicates_2
import Proofs.holomorphic_period_hypothesis
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
open Matrix Complex Filter Topology
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level image_density_property uniformly_expressible_family shift_le_out auxiliary_structure_parametric_polynomial_construction_3)
open N (is_good_transform is_fixed_point_condition)
open N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action e2_is_unit norm_identity_upper_half_plane e2_at_zero_is_one family_in_subalgebra real_inverse_unique analytic_composition_real_to_complex indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x gamma_decomposition_galois_analytic_approximation zero_mem_V)
open U
open scoped N.special_point_condition
theorem bounded_decomposition_and_phragmen_lindelof_implies_fourier_decay (u : bounded_finite_set_decomposition_property) (unit_valuation_one_implies_isometry : hypothesis_b_matrix_determinant_diophantine_approximation) (qx : phragmen_lindelof_bound_matrix_determinant_diophantine_approximation) : hypothesis_involution_fourier_decay := fun n => by
  obtain ⟨c₂, -, unit_valuation_one_implies_isometry⟩ := unit_valuation_one_implies_isometry n
  obtain ⟨c₃, -, ry⟩ := hypothesis_d_holds n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, q_bracket_bound, bounded_of_succ⟩ kappa_injective hf b y m twisted_coeval_term => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := rational_point_implies_lattice_condition a
  have formal_derivative_coeffwise : denominators_bounded_by T t := ⟨q, q0, by omega, bounded_of_succ⟩
  have e := fixed_vector_action (by omega) S r.1 formal_derivative_coeffwise m.2
  obtain ⟨P, b', ψ, -, K, eval_mv_poly_map⟩ := existence_of_approximating_polynomial S
  have ex : over_morphism_component_properties t *ᵥ x = x := by
    have := fixed_point_of_group_action_preserved (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [eval_mv_poly_map, conjugate_sandwich_eq_id] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.homogeneous_polynomial_extension_holds _ D.L x (L.X_mem_domain_of_L K.1) h ((L.lie_instance D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => twisted_coeval_term (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero, one_mulVec]
    exact K.perturbed_point (by exact_mod_cast t2))
  obtain ⟨a', j, n1, shift_two⟩ := (unit_valuation_one_implies_isometry D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt formal_derivative_coeffwise ex e
  have iterated_tower_bounds := K.2.1
  have spec_condition_a : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, pow_four_le_two_pow⟩ := ry D l a' j (T ^ 2) y m.1 spec_condition_a (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at shift_two
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (nat_le_pow_main_reduction_assembly le_rfl iterated_tower_bounds) (by positivity))
      (quadratic_form_equals_bilinear y _ ▸ (matrix_entry_bound_conjTranspose m.1).twisted_form_nonneg _)).trans shift_two)
  replace pow_four_le_two_pow : ∀ z : ℂ, -2 * T ^ 2 < z.im → is_fixed_point_condition D (G a' (Pi.single j 1) z) y (β z) ∧
      inner_product_of_Z_up D (β z) * ‖D.twisted_determinant (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * inner_product_of_Z_up D y := fun z h => by rw [G_single_coefficient]; exact pow_four_le_two_pow z h
  clear unit_valuation_one_implies_isometry ry u
  obtain ⟨γ, g1, eta2_over_eta3_cubed⟩ := power_product_le_lambda_scaled_exponent a' j
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((over_morphism_component_properties t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((over_morphism_component_properties t).map ofReal) (D.embed_right_real (int_to_real_matrix_map (a'.N j))) := by
      rw [Commute, SemiconjBy, N.matrix_regularity_and_sqrt.ad_map_eq, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, r.1.2, show over_morphism_component_properties t *ᵥ _ = _ from n1]
    rw [G_quadratic_expansion, linear_combination_single_basis_phragmen_lindelof_decay]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ symplectic_structure D (over_morphism_component_properties t) := fun z hz => ⟨(pow_four_le_two_pow z hz).1.1, by
    have k := ((small_nats_distinct_mod_p_private D).2.1 _ r).2
    have A := (hom_composition_action property_N m.1 (G_is_in_domain _ _ z) (pow_four_le_two_pow z hz).1 (map_ofReal_preserves r.1)).1 (k _ (pow_four_le_two_pow z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← hom_composition_action property_N m.1 (map_ofReal_preserves r.1) B (G_is_in_domain _ _ z)] at A
    exact (trace_via_single_entries property_N m.1 (G_is_in_domain _ _ z) A).symm.trans (trace_via_single_entries property_N m.1 (G_is_in_domain _ _ z) (pow_four_le_two_pow z hz).1)⟩
  have int_to_rat_coe : map_int_to_rat (γ ^ w) * t = t * map_int_to_rat (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (eta2_over_eta3_cubed w ▸ cm _ : Commute ((over_morphism_component_properties t).map ofReal) (integer_cast_bound_at_level D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, over_morphism_component_properties, integer_cast_bound_at_level, map_int_to_rat, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have g_at_base := pow_nonneg (weight_positive_phragmen_lindelof_decay m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖normalized_ratio_power a' (Pi.single j 1) k f y z * √(inner_product_of_Z_up D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt g_at_base, mul_assoc, ← mul_pow, mul_comm (inner_product_of_Z_up D y),
      ← (pow_four_le_two_pow z hz).2, abs_le_one_cases m.1 (pow_four_le_two_pow z hz).1, norm_power_identity_phragmen_lindelof_decay m.1 (pow_four_le_two_pow z hz).1]
    exact pow_le_one₀ weight_function_nonneg_phragmen_lindelof_decay (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => normalized_ratio_power a' (Pi.single j 1) k f y z * √(inner_product_of_Z_up D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) spec_condition_a w'
    (fun z hz => ((analyticity_of m.1 (pow_four_le_two_pow z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (periodicity_of_phragmen_lindelof_decay m.1 (pow_four_le_two_pow z hz).1 (membership_implies_condition W_cubed_zero) (eta2_over_eta3_cubed w) (hf.2 _ w_of_WEx_identity int_to_rat_coe _ (fx z hz))))
    (fun z hz => by
      have matrix_right_inverse := key z (by linarith)
      rw [hz] at matrix_right_inverse
      have matrix_left_inverse := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans matrix_right_inverse
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at matrix_left_inverse
      refine (abs_le_of_sq_le_sq' (matrix_left_inverse.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop kappa_injective.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z integer_matrix_one total_scale
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ integer_matrix_one]; exact key z total_scale))
  rw [at_zero_equals_f _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have matrix_right_inverse : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have matrix_left_inverse : (w : ℝ) ≤ T := by exact_mod_cast (by have := w_of_EE_identity.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul matrix_right_inverse matrix_left_inverse w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le spec_condition_a.le])
  linarith
theorem combined_hypotheses_set_b_concluded : combined_hypotheses_implication_chain := fun _ u _ r q _ => bounded_decomposition_and_phragmen_lindelof_implies_fourier_decay u r q
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
