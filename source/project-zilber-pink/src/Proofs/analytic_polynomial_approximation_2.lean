import Proofs.rational_polynomial_approx
import Proofs.holomorphic_inverse_norm_bound
import Proofs.projection_intertwining
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Complex Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {D : data_bundle_almost_complex_lattice_automorphic}

def analytic_with_poly_derivatives {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (V : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) (e : ℕ) (W : ℝ) (Y : ℕ) : Prop :=
  ∃ (m : ℕ) (I : Fin (e + 1) → κ) (Ψ : (Fin m → ℂ) → Fin e → ℂ), m ≤ D.n ∧ DifferentiableOn ℂ Ψ (ball 0 W⁻¹) ∧
    (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) ∧ (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) ∧
    ∀ (ν : Fin m → ℕ) (Q : ℕ), 0 < Q → (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → ∃ (α : sq_matrix D.n ℚ) (N : ℕ),
      (N : ℝ) ≤ ((Q ^ Y * W) ^ 2) ^ D.n ∧ integral_matrix_structure D N α ∧ map_to_real_x α *ᵥ y - y ∈ real_span_lie V ∧
        matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ (map_to_real_x α *ᵥ y) ∘ I) (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q))

theorem integral_matrix_structure.submonoid_element_is_nonsingular {N : ℕ} {α : sq_matrix D.n ℚ} (h : integral_matrix_structure D N α) : uniformly_expressible_family D (map_to_real_x α) := by
  have := h.det.isUnit.map (Rat.castHom ℝ)
  rw [RingHom.map_det] at this
  exact ⟨⟨this, hom_equivariance_of_ad h.hom⟩, h.hom.2⟩
theorem coord_change_map {n m : ℕ} {V : nat_le_mul_class n} {a : Fin m → vec_2 n ℤ} {E : ℝ} (A_succ2_E1 : 1 ≤ E) (basis_product : m ≤ n) (b : ∀ l i, |(a l i : ℝ)| ≤ E)
    (li : LinearIndependent ℚ fun l => cast_vec_int_to_rat (a l)) (sp : V ≤ Submodule.span ℚ (Set.range fun l => cast_vec_int_to_rat (a l))) {μ : Fin m → ℕ}
    (mu_is_nonzero : ∀ l, 0 < μ l) {ξ : vec_2 n ℂ} (h : ξ ∈ cons_bit V) : ∃ w : Fin m → ℂ, (∑ l, (w l * μ l) • fun i => (a l i : ℂ)) = ξ ∧
      ‖w‖ ≤ n * (n.factorial * E ^ n) * ‖ξ‖ := by
  have le : cons_bit V ≤ Submodule.span ℂ (Set.range fun l i => (a l i : ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp hx)
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => r l, funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, Finset.sum_apply]⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le h)
  refine ⟨fun l => c l / μ l, Finset.sum_congr rfl fun l _ => by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (mu_is_nonzero l).ne')],
    le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun l => ?_) ((integer_linear_indep_norm_bound a A_succ2_E1 b li c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 basis_product) (mul_le_mul (Nat.cast_le.2 (Nat.factorial_le basis_product)) (pow_le_pow_right₀ A_succ2_E1 basis_product) (by positivity)
        (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)))⟩
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (mu_is_nonzero l))).trans (norm_le_pi_norm c l)

open Polynomial in
theorem extend_negative_coefficient (c : chart_data_structure D) : ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) V y (E : ℝ) (Y m : ℕ) (a : Fin m → vec_2 D.n ℤ),
    2 ≤ E → D.compatible_tau_lie V y → 1 + ‖y‖ ≤ E → Y + 1 ≤ E → m ≤ D.n →
    (∀ l, cast_vec_int_to_rat (a l) ∈ V ∧ (∀ i, |(a l i : ℝ)| ≤ E) ∧ ∃ G q μ, adjoin_element_structure D (a l) Y G q μ) → LinearIndependent ℚ (fun l => cast_vec_int_to_rat (a l)) →
    V ≤ Submodule.span ℚ (Set.range fun l => cast_vec_int_to_rat (a l)) → (∀ t, uniformly_expressible_family D t → t *ᵥ D.y₀ = y → ∃ (i₀ : κ) (I : Fin c.N → κ),
      AnalyticOnNhd ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd D.y₀) E⁻¹) ∧
      (∀ v ∈ ball (c.cd D.y₀) E⁻¹, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖proportional_entries_from θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      E⁻¹ ≤ ‖(fderiv ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) (c.cd D.y₀)).det‖) → analytic_with_poly_derivatives θ V y (D.product_height V y) (E ^ k) Y := by
  obtain ⟨Φ, T, ε, K, ε0, K0, fderiv_phi_at_identity, h_subst_result, h_fintype_8, h_open_ball⟩ := antitone_relation_membership c
  obtain ⟨S, hS⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := D)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin D.n × Fin c.N => ‖c.B p.1 p.2‖
  obtain ⟨k, hk⟩ := real_polynomial_big_O_power (4 * X ^ 2 + 2 * (C (D.n : ℝ) * (C |S| * X) * (C (D.n : ℝ) * (C (D.n : ℝ) * (2 * X ^ 2) + 1) ^ D.n * (C |S| * X))) *
    (4 * X ^ 2) * (C ε⁻¹ + C K * X) + C (D.n : ℝ) * (C (D.n.factorial : ℝ) * X ^ D.n) * (C (D.n : ℝ) * (C |S| * X) * (C (c.N : ℝ) * C |B| *
      (X * (C (c.N : ℝ) * (C (c.N.factorial : ℝ) * (6 * X) ^ c.N) * C (D.n : ℝ))))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun κ _ θ V y E Y m a E2 h one_le_y_x eigenvalue_condition_pullback basis_product ha li sp hu => ?_⟩
  replace hk := hk E E2
  have A_succ2_E1 : 1 ≤ E := one_le_two.trans E2
  have mu_prime_at_base : 0 < E := one_pos.trans_le A_succ2_E1
  have vanishing_propagation : 0 < E ^ k := pow_pos mu_prime_at_base k
  generalize E ^ k = W at hk vanishing_propagation ⊢
  obtain ⟨g, g', submonoid_element_is_nonsingular, ra', e, hg⟩ := exists_inverse_pair_acting_on_y0 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ |S| * E ∧ ‖g'.map ofReal i j‖ ≤ |S| * E := fun i j => by
    have s := hS g submonoid_element_is_nonsingular.1 i j
    have t := mul_le_mul (le_abs_self S) one_le_y_x (by positivity) (abs_nonneg S)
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
  generalize D.n * (|S| * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * (|S| * E)) = R at vanishing_condition_set hk pair_relation_def
  obtain ⟨i₀, I₀, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hu g submonoid_element_is_nonsingular hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => proportional_entries_from θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 triple_product_of_t_minus_one_is_zero
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v boolean_component_weight => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (proportional_entries_from θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (double_submodule_via_product v boolean_component_weight).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * ε⁻¹ := by positivity
  have sum_bounded_by_next_growth : 0 ≤ K * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℝ, J = D.n * (|S| * E) * (c.N * |B| * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have eisenstein_lambert_series : 0 ≤ J := by rw [left_kernel_of_one_minus_eps]; positivity
  have opaque_implication_3 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * ε⁻¹ + K * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [left_kernel_of_one_minus_eps]; ring) hk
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
    have k_leq_R_bound := matrix_vec_mul_norm_bound (abs_nonneg B) (fun i j => (hB (i, j)).trans (le_abs_self B)) (T (g'.map ofReal *ᵥ ξ))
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
