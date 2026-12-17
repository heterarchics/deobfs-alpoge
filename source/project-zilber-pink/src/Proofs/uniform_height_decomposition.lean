import Proofs.matrix_block_embedding
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (general_block_matrix existence_of_bounded_extension)
variable {g r : ℕ}

theorem entry_and_determinant_bounds (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (existence_bound_nat_param : group_element_matrix_bound) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ symm_implies g,
    ∀ (γ : multiplicative_submultiplicative g) (B : ℝ), 1 ≤ B → shift_le_out B (cast_to_complex τ) → hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ) → shift_le_out (K * B) (coord_is_special ℝ γ) := by
  obtain ⟨c', h', existence_bound_nat_param⟩ := existence_bound_nat_param g c hc
  have matrix_right_inverse : 0 < c⁻¹ / c' := by positivity
  have matrix_left_inverse : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, W_cubed_zero, -⟩, -⟩ := existence_bound_nat_param _ hr
  have y0_in_domain_X : ∀ i, 0 < (multiplicative_action_instance γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (multiplicative_action_instance γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : coord_is_special ℝ γ *ᵥ coord_is_special ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show coord_is_special ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, coord_is_special, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (cauchy_schwarz_like_inequality_number_theoretic_transfer l1 τ hτ B hb (coord_is_special ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ, e, quadratic_form_single_basis_eq_diagonal, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * neg_j_times_tau (multiplicative_action_instance γ.1 τ) (.inl i) (.inl i) ≤ (multiplicative_action_instance γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (W_cubed_zero (.inl i) (.inl i))
    have a_le_t_minus_invR_times_J_with_Q : c' ≤ B * (multiplicative_action_instance γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (y0_in_domain_X i)] at a_le_t_minus_invR_times_J_with_Q
    rwa [le_inv_mul_iff₀ h']
  have q_bracket_bound : shift_le_out ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (neg_j_times_tau (multiplicative_action_instance γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((W_cubed_zero (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((W_cubed_zero (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have pm_identity := right_J_multiplication _ _ q_bracket_bound
  rw [neg_j_times_tau, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at pm_identity
  have := operator_norm_bound_composition_number_theoretic_transfer l1 τ _ hr.1 _ 1 (coord_is_special ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) pm_identity
    (fun x => by rw [rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem decomposition_of_gamma_and_T (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    ∃ (γ₀ : multiplicative_submultiplicative g) (b : theta_series_lie_algebra.is_product_function g r ℚ) (c : neighborhood_structure r ℚ), omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) b c ∧ delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T) ∧
      map_to_real_x b = abs_ev (multiplicative_action_instance γ.1 T) - coord_is_special ℝ γ₀ * abs_ev T ∧
      map_to_real_x c = (at_5 (multiplicative_action_instance γ.1 T)).map re - (at_5 T).map re - (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (coord_is_special ℝ γ₀ * abs_ev T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (double_poly_map g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 p
  obtain rfl : omega_is_good γ₀.1 = α := (congrArg omega_is_good e1).trans ((congrArg submatrix_top_left_sum_type e).trans (((double_poly_map g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have e2 : toR (omega_is_good γ₀.1) = coord_is_special ℝ γ₀ := by ext i j; simp [toR, omega_is_good, coord_is_special]
  have k := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (choice_q_H_pi_bound _).1, e2] at k
  obtain ⟨-, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (((choice_q_H_pi_bound g).2.2.2 _ h0).2 (delta_i T) hT.2).1 (coord_is_special ℝ γ₀ * abs_ev T + map_to_real_x b)
    (at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (coord_is_special ℝ γ₀ * abs_ev T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, make_tuple, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at double_submodule_via_product triple_product_of_t_minus_one_is_zero u4
  refine ⟨γ₀, b, c, e, by rw [double_submodule_via_product, (choice_q_H_pi_bound g).1], by rw [triple_product_of_t_minus_one_is_zero, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (coord_is_special ℝ γ₀ * abs_ev T) = x
  ext i j
  simp [real_cast_bound_at_level]

theorem main_result_height_bounds_and_theta_series_approximation_4 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (existence_bound_nat_param : group_element_matrix_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) : existence_of_bounded_extension := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := entry_and_determinant_bounds l1 choice_q_H_pi_bound existence_bound_nat_param g hc
  let ι := {x : triplet_structure (g + r) × multiplicative_submultiplicative (g + r) × ℝ // x.1 ∈ extended_siegel_domain g r ∧ 2 ≤ x.2.2 ∧ general_block_matrix x.2.2 x.1 ∧ fixes_low_vectors x.2.1 ∧
    bounded_element_condition c (multiplicative_action_instance x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 g_inverse_lipschitz eventually_property_c_at_top using fun i : ι => decomposition_of_gamma_and_T choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed i.2.2.2.2.1 i.2.1
  have p1 : matrix_entrywise_polynomial_growth_bound B fun i => coord_is_special ℝ (γ₀ i) := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational ((polynomial_growth_bound_matrix_dominated_growth.const hB K).mul (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i : ι => i.2.2.2.1.2.1)
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound B fun i => map_to_real_x (b i) := ((matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (F := fun i : ι => abs_ev (multiplicative_action_instance i.1.2.1.1 i.1.1)) (polynomial_growth_bound_matrix_dominated_growth.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).sub_2 hB p2).congr g_inverse_lipschitz
  have pow_four_le_two_pow : matrix_entrywise_polynomial_growth_bound B fun i => (at_5 (multiplicative_action_instance i.1.2.1.1 i.1.1)).map re := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have ad_H_is_diagonalizable : matrix_entrywise_polynomial_growth_bound B fun i => map_to_real_x (s i) := ((pow_four_le_two_pow.sub_2 hB (matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i : ι => i.2.2.2.1.2.2).replace_form).sub_2 hB
    ((((p2.transpose_2.mul hB (matrix_entrywise_polynomial_growth_bound.const hB _)).mul hB two_pow_le_ack_three).sub_2 hB ((two_pow_le_ack_three.transpose_2.mul hB (matrix_entrywise_polynomial_growth_bound.const hB _)).mul hB p2)).smul hB _)).congr eventually_property_c_at_top
  have q_bracket_bound : matrix_entrywise_polynomial_growth_bound B fun i => omega_is_good (γ₀ i).1 := fun p q => (p1 p q).Le_antitone fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have ev_negation_identity : matrix_entrywise_polynomial_growth_bound B b := fun p q => (two_pow_le_ack_three p q).Le_antitone fun i => (Rat.norm_cast_real _).ge
  have field_extension_rational_function_closure : matrix_entrywise_polynomial_growth_bound B s := fun p q => (ad_H_is_diagonalizable p q).Le_antitone fun i => (Rat.norm_cast_real _).ge
  have pointwise_has_witness := ev_negation_identity.transpose_2.mul hB (matrix_entrywise_polynomial_growth_bound.const hB (J (Fin g) ℚ))
  have h_mono_bound_4 : matrix_entrywise_polynomial_growth_bound B fun i => six_zero_instance (omega_is_good (γ₀ i).1) (b i) (s i) := matrix_entrywise_polynomial_growth_bound.sub' (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv q_bracket_bound (matrix_entrywise_polynomial_growth_bound.growth_from_cols (matrix_entrywise_polynomial_growth_bound.const hB 0) ev_negation_identity)
    (by rintro (p | p) q; exacts [(pointwise_has_witness.mul hB q_bracket_bound).neg_2 p q, polynomial_growth_bound_matrix_dominated_growth.const hB 0])
    (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv (matrix_entrywise_polynomial_growth_bound.const hB 1) (field_extension_rational_function_closure.sub_2 hB ((pointwise_has_witness.mul hB ev_negation_identity).smul hB _)) (matrix_entrywise_polynomial_growth_bound.const hB 0) (matrix_entrywise_polynomial_growth_bound.const hB 1))) _ _
  have bounded_solvability : matrix_entrywise_polynomial_growth_bound B fun i => i.1.2.1.1 := fun p q => ((h_mono_bound_4.congr e1) p q).Le_antitone fun i => (Int.norm_cast_rat _).ge
  have h_nonneg_product_2 : matrix_entrywise_polynomial_growth_bound B fun i => i.1.2.1⁻¹.1 := ((matrix_entrywise_polynomial_growth_bound.const hB _).mul hB bounded_solvability.transpose_2).mul hB (matrix_entrywise_polynomial_growth_bound.const hB _)
  obtain ⟨e, he⟩ := (matrix_entrywise_polynomial_growth_bound.growth_from_cols bounded_solvability h_nonneg_product_2).extract_witness_from_existential_bounded_field_degree_framework hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
