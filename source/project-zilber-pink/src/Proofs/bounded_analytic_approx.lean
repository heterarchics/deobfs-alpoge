import Proofs.bounded_approximation
import Proofs.ackermann_growth_bounds
import Proofs.polynomial_eval_growth
import Proofs.combined_product_expression

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Complex Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
local notation "C_times_X_plus_n2" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem bounded_matrix_existence {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (c : chart_data_structure D) (_ : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c.N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (galois_span : fast_growing_bounds_algebraic.bounded_approximation_properties_2.phi_T_existence D normalized_valuation_ratio_diophantine_approximation_and_valuation c) (hS : ∀ g, uniformly_expressible_family D g → ∀ i j,
    |g i j| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ k ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => extend_negative_coefficient c) k := by
  obtain ⟨Φ, T, ε0, K0, fderiv_phi_at_identity, h_subst_result, h_fintype_8, h_open_ball⟩ := galois_span
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  obtain ⟨k, matrix_right_inverse, hk⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.aeval_exponent_bound (4 * C_times_X_plus_n2 ^ 2 + 2 * (D.n * (normalized_valuation_ratio_diophantine_approximation_and_valuation * C_times_X_plus_n2) * (D.n * (D.n * (2 * C_times_X_plus_n2 ^ 2) + 1) ^ D.n * (normalized_valuation_ratio_diophantine_approximation_and_valuation * C_times_X_plus_n2))) *
    (4 * C_times_X_plus_n2 ^ 2) * (normalized_valuation_ratio_diophantine_approximation_and_valuation + normalized_valuation_ratio_diophantine_approximation_and_valuation * C_times_X_plus_n2) + D.n * (D.n.factorial * C_times_X_plus_n2 ^ D.n) * (D.n * (normalized_valuation_ratio_diophantine_approximation_and_valuation * C_times_X_plus_n2) * (c.N * normalized_valuation_ratio_diophantine_approximation_and_valuation *
      (C_times_X_plus_n2 * (c.N * (c.N.factorial * (6 * C_times_X_plus_n2) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at matrix_right_inverse
  refine ⟨k, matrix_right_inverse.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun κ _ θ V y E Y m a E2 h one_le_y_x eigenvalue_condition_pullback basis_product ha li sp hu => ?_⟩
  replace hk := hk E E2
  have A_succ2_E1 : 1 ≤ E := one_le_two.trans E2
  have mu_prime_at_base : 0 < E := one_pos.trans_le A_succ2_E1
  have vanishing_propagation : 0 < E ^ k := pow_pos mu_prime_at_base k
  generalize E ^ k = W at hk vanishing_propagation ⊢
  obtain ⟨g, g', submonoid_element_is_nonsingular, ra', e, hg⟩ := exists_inverse_pair_acting_on_y0 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * E := fun i j => by
    have s := hS g submonoid_element_is_nonsingular i j
    have t := mul_le_mul (le_refl (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)) one_le_y_x (by positivity) K0.le
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) eigenvalue_condition_pullback 2
  obtain ⟨P, polynomial_expression_quadratic_form_packing_bounds, subtype_mem_t⟩ := pi_tensor_product (V := V) (y := y) (fun l => componentwise_approximation (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at polynomial_expression_quadratic_form_packing_bounds subtype_mem_t
  have vanishing_condition_set := (compatible_family_truncated_gauge_approximation.const (by positivity) fun i j => (gb i j).2).mul ((polynomial_expression_quadratic_form_packing_bounds.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) basis_product))).mul (compatible_family_truncated_gauge_approximation.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [parabolic_automorphism_structure.ad_linear_expansion (map_ofReal_preserves ra'.1).2 (map_ofReal_inverse e'), ad_finset_sum, mul_assoc]
    simp only [ad_smul_linear_bilinear_symplectic_bounds]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, map_ofReal_inverse e', eA] at vanishing_condition_set
  have pair_relation_def := vanishing_condition_set.extract_witness_from_existential_bounded_field_degree_framework.1
  generalize D.n * ((normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * E)) = R at vanishing_condition_set hk pair_relation_def
  obtain ⟨i₀, I₀, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hu g submonoid_element_is_nonsingular hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => proportional_entries_from θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 triple_product_of_t_minus_one_is_zero
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v boolean_component_weight => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (proportional_entries_from θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (double_submodule_via_product v boolean_component_weight).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⁻¹⁻¹ := by positivity
  have sum_bounded_by_next_growth : 0 ≤ (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℝ, J = D.n * ((normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * E) * (c.N * (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have eisenstein_lambert_series : 0 ≤ J := by rw [left_kernel_of_one_minus_eps]; positivity
  have opaque_implication_3 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⁻¹⁻¹ + (normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [left_kernel_of_one_minus_eps, inv_inv]; ring) hk
  obtain ⟨c1, c2, abs_le_one_cases⟩ := swap_sum_components vanishing_condition_set (by positivity) ε0 K0 fderiv_phi_at_identity h_subst_result (inv_pos.2 mu_prime_at_base) u1.differentiableOn vanishing_propagation (by rw [inv_inv]; linarith only [hk, t2, sum_bounded_by_next_growth, opaque_implication_3])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, sum_bounded_by_next_growth, opaque_implication_3]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, opaque_implication_3])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : vec_2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(h_fintype_8 _).1, hΛ] at abs_le_one_cases
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact transfer_structure_congruence.Ab.pm_y0_idempotent h.1 x
    have p2 := transfer_structure_congruence.Ab.pm_intertwining_relation ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have two_pow_le_ack_three : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(h_fintype_8 _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, map_ofReal_inverse e, one_mulVec]
    have bound_iterated := matrix_vec_mul_norm_bound (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have k_leq_R_bound := matrix_vec_mul_norm_bound K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have card_le_two_pow_T := inverse_function_norm_lower_bound A_succ2_E1 u1.differentiableOn ub triple_product_of_t_minus_one_is_zero (T (g'.map ofReal *ᵥ ξ))
    rw [two_pow_le_ack_three, Fintype.card_fin] at bound_iterated
    rw [Fintype.card_fin] at k_leq_R_bound
    rw [hΛ] at card_le_two_pow_T
    exact (bound_iterated.trans (mul_le_mul_of_nonneg_left (k_leq_R_bound.trans (mul_le_mul_of_nonneg_left card_le_two_pow_T (by positivity))) (by positivity))).trans_eq
      (by rw [left_kernel_of_one_minus_eps]; ring)
  obtain ⟨I', hI⟩ := injective_linear_map_index_bound _ (slice_finrank_eq_dim h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.product_height V y : ℝ) ≤ D.n := Nat.cast_le.2 ((slice_finrank_eq_dim h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (of_Over_pair (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', basis_product,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q Q_nonneg_diagonal hz => ?_⟩
  · obtain ⟨ξ, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := hI τ
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := coord_change_map A_succ2_E1 basis_product (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 vanishing_propagation))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((abs_le_one_cases w).trans (congrArg Λ w_of_EE_identity))).trans c0_prime_bound), w_of_WEx_identity.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (n0_times_c0_cubed_bound.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) eisenstein_lambert_series)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, sum_bounded_by_next_growth]) (norm_nonneg τ)
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := c1 _ hz
  obtain ⟨α, N, n1, shift_two, degree_triple, square_cubic_bound⟩ := subtype_mem_t _ _ fun l => rational_point_approximation_analytic_polynomial_approximation (hc l) hT h (ha l).1 (ν l) Q_nonneg_diagonal
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt integer_matrix_one)
  have paired_weight_bracket_h_e_o : (g' * (map_to_real_x α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [map_ofReal_mul_local_invertibility_and_analytic_estimates, map_ofReal_mul_local_invertibility_and_analytic_estimates, ← degree_triple, show (map_to_real_x α).map ofReal = map_ofReal_formula α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (h_open_ball _ (positive_component_mul ra' (positive_component_mul shift_two.submonoid_element_is_nonsingular submonoid_element_is_nonsingular)) (by rwa [paired_weight_bracket_h_e_o]))
  beta_reduce at p
  rw [paired_weight_bracket_h_e_o, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (double_submodule_via_product _ power_p_minus_one_in_closure).1
  have bad_prime_condition : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 Q_nonneg_diagonal)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le bad_prime_condition (one_le_pow₀ A_succ2_E1))) basis_product).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, sum_bounded_by_next_growth, opaque_implication_3]) (by positivity)) 2) _)), shift_two, square_cubic_bound y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem index_shift_property {m c : ℕ} (to_onnf_abbrev : fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : perturbed_evaluation_nonvanishing => h m) c) : fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : perturbed_evaluation_nonvanishing => vanishing_with_analytic_bound_implies_zero h m) c := by
  refine fun e j Q W Ψ Φ ax_schining_main d b r h hQ z => vanishing_val_implies_zero h fun τ => ?_
  have vanishing_propagation : 0 < W := one_pos.trans_le ax_schining_main
  have Q_nonneg_diagonal : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have bad_prime_condition : (Q : ℂ) ≠ 0 := by exact_mod_cast Q_nonneg_diagonal.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (affine_substitution (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [affine_substitution_eval_identity]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ bad_prime_condition, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) Q_nonneg_diagonal.le
  have A_succ2_E1 : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ Q_nonneg_diagonal, inv_mul_eq_div, lt_div_iff₀ vanishing_propagation]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) A_succ2_E1).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ ax_schining_main three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 ring_int_embedding (by positivity)))
  have P0 := to_onnf_abbrev j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((affine_substitution_degree_bound _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := taylor_remainder_bound_analytic_polynomial_approximation (inv_pos.2 vanishing_propagation) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) vanishing_propagation.le) 2) (by norm_num))) vanishing_propagation.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ bad_prime_condition, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 Q_nonneg_diagonal.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ Q_nonneg_diagonal,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ring_int_embedding (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix MvPolynomial Metric
local notation "C_times_X_plus_n2" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem bounded_coefficient_existence_analytic_polynomial_approximation {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (to_onnf_abbrev : ∀ e, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : perturbed_evaluation_nonvanishing => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : perturbed_evaluation_nonvanishing => polynomial_vanishing_implies_zero_analytic_polynomial_approximation (D := D) h k₀) c := by
  have h0 := fun m => index_shift_property (to_onnf_abbrev m)
  obtain ⟨c, matrix_right_inverse, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.aeval_exponent_bound (k₀ + D.n * (2 * (C_times_X_plus_n2 * (12 + 3 * C_times_X_plus_n2 + 2 * C_times_X_plus_n2 + C_times_X_plus_n2 ^ (2 * D.n + 3) + 1) + C_times_X_plus_n2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at matrix_right_inverse
  refine ⟨c, matrix_right_inverse.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun κ θ V y e X W Y span_of_pair h_proper_analytic_action_2 ax_schining_main h_ideal_coeff ⟨m, I, Ψ, basis_product, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
  have eval_ring_hom_transcendence_valuation_bounds_3 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_proper_analytic_action_2 : Y ≤ X + j := by linarith
  replace h_ideal_coeff : W ≤ Real.exp (X + j) := h_ideal_coeff.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at eval_ring_hom_transcendence_valuation_bounds_3 h_proper_analytic_action_2 h_ideal_coeff hc z
  have edge_valuation_dichotomy : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_ideal_coeff 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) eval_ring_hom_transcendence_valuation_bounds_3 _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have choice_q_H_pi_bound : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ ax_schining_main d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, shift_two, degree_triple, s, -, square_cubic_bound⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [square_cubic_bound, homogeneous_eval_scalar_mul hΦ, z α N shift_two (le_trans ?_ (Real.exp_le_exp.2 hc)) degree_triple, mul_zero]
  have m_divisible_by_three : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) choice_q_H_pi_bound Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_proper_analytic_action_2 (by positivity))))) h_ideal_coeff (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) m_divisible_by_three 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix MvPolynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
set_option maxSynthPendingDepth 3
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem coefficient_relation {c₁ c₂ : ℕ} (h1 : fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : nonvanishing_integer_point => h D) c₁) (h2 : fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : main_claim_30 => h D) c₂) :
    fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : main_claim_30 => basis_decomposition_with_bounds (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => ext_galois_basis (fun t => cast_vec_int_to_rat t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, adjoin_element_structure D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (affine_substitution (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [affine_substitution_eval_identity, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h1 V y B 1 _ o sp ((affine_substitution_degree_bound _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (pow_four_le_two_pow i).trans_eq (by push_cast; ring)
  exact two_pow_le_ack_three ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (ad_self_zero _))).1 s⟩, rfl⟩))))
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Filter almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H
open Module (finrank)
local notation "C_times_X_plus_n2" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def number_field_height_bounds_2 {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.compatible_tau_lie V y → D.valuation_divisibility_property_bounded_integer_matrix_constructions V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ analytic_with_poly_derivatives (C.θ 3) V y (D.product_height V y) (Real.exp (X ^ k₁) ^ k) Y
theorem bounded_solution_existence_analytic_polynomial_approximation {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (to_onnf_abbrev : ∀ e, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : perturbed_evaluation_nonvanishing => h e) (2 * e + 3)) {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {k k₁ sign_form : ℕ} (_ : k ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (_ : k₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (matrix_right_inverse : 1 ≤ k₁) (bounded_of_succ : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (determinant_nat_abs : (transpose_relation D.L ℤ).det.natAbs ^ 2 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : (S.C D).r 3 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (weight_div_mul_left : fast_growing_bounds_algebraic.diophantine_approximation_and_covering.exp_decay_bound_diophantine_approximation_and_covering sign_form (S.C D))
    (h1 : number_field_height_bounds_2 (S.C D) k k₁ sign_form) : ∃ c ≤ fast_growing_bounds_algebraic.A 40 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : homogeneous_polynomial_vanishing_lie_adjugation_intertwining S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := bounded_coefficient_existence_analytic_polynomial_approximation (D := D) f_preserves_bound to_onnf_abbrev _ determinant_nat_abs bounded_of_succ
  obtain ⟨e, e1, he⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.aeval_exponent_bound (((k + 1) * ((S.C D).r 3 * (C_times_X_plus_n2 * C_times_X_plus_n2) + C_times_X_plus_n2) ^ k₁ + C_times_X_plus_n2) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := weight_div_mul_left y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth property_N hi ho)
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ
  obtain ⟨o', ws', md'⟩ := bounded_lattice_approximation.transpose_2 field_property_instance f_property g o
  have eta_pos := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have span_of_pair : 2 ≤ X₀ := by linarith
  have height_zero_real : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) eta_pos (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, one_le_y_x, twisted_coeval_term⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) sign_form.cast_nonneg)) o' (bounded_lattice_approximation.map_preserves_dependence g d) (by linarith) (by linarith) (by
    rw [Z.ultraproduct_germs_and_hyperfilter.H_invariance_under_gamma b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth property_N hi ho))
  rw [md'] at twisted_coeval_term
  have flattening_exists : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at one_le_y_x twisted_coeval_term flattening_exists mono
  have h_ker_eq : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) twisted_coeval_term
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N submonoid_element_is_nonsingular n m => ?_⟩
  obtain ⟨x, x1, c0_prime_bound⟩ := ws'.ge ⟨submonoid_element_is_nonsingular.hom.2 _ o'.1, m⟩
  replace c0_prime_bound : multiplicative_action_instance γ x = map_to_real_x α *ᵥ multiplicative_action_instance γ y := c0_prime_bound
  have bool_flag_fin4 := (integral_matrix_structure.int_vec_to_rat (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (inv_mem hγ))).mul (submonoid_element_is_nonsingular.mul (integral_matrix_structure.int_vec_to_rat g))
  rw [one_mul, mul_one] at bool_flag_fin4
  have ex : W.integrality_conditions_main (int_vec_to_rat γ⁻¹ * (α * int_vec_to_rat γ)) y = x := by
    show map_to_real_x (int_vec_to_rat γ⁻¹ * (α * int_vec_to_rat γ)) *ᵥ y = x
    rw [rat_det_mul, rat_det_mul, ← mulVec_mulVec, ← mulVec_mulVec, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, ← c0_prime_bound, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
  have integer_matrix_one := z _ _ bool_flag_fin4.hom bool_flag_fin4.bounded_of_succ (((Real.log_le_iff_le_exp (Nat.cast_pos.2 bool_flag_fin4.bounded_of_succ.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, twisted_eval_hom⟩ := (b.sep x x1.1 _ (bounded_lattice_approximation.action_preserves_parabolic g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at integer_matrix_one
  rw [← c0_prime_bound, twisted_eval_hom]
  exact (homogeneous_eval_scalar_mul hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [integer_matrix_one, mul_zero])
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
