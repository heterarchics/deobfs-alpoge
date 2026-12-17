import Proofs.lie_subalgebra_coefficients
import Proofs.bounded_family_coincidence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G

theorem adic_cover_finite_subcover (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := number_theoretic_transfer.exponential_dominates_linear_number_theoretic_transfer (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_sum_le_height : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY map_eq_target card_le_two_pow_T => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le card_le_two_pow_T
  set E := Real.exp Z with h_k_exists_3
  have h_pow_le_e : Z + 1 ≤ E := Real.add_one_le_exp Z
  have fourier_parity : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 map_eq_target
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with left_kernel_of_one_minus_eps
  have q_bracket_bound : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have eisenstein_lambert_series : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_log_height_nonneg_2 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 eisenstein_lambert_series
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have pm_identity : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have s_unit_equation_bound : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ fourier_parity
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_log_height_nonneg_2, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul pm_identity s_unit_equation_bound (Nat.cast_nonneg _) (by positivity)
  have a_le_t_minus_invR_times_J_with_Q : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 eisenstein_lambert_series, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, a_le_t_minus_invR_times_J_with_Q.trans ?_, a_le_t_minus_invR_times_J_with_Q.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul card_le_two_pow_T hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_log_height_nonneg_2, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ fourier_parity (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_sum_le_height.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem bound_matrix_monotone {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : bounded_rational_submodule U N) (hN : N ≤ N') : bounded_rational_submodule U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem orthogonal_idempotent_decomposition_spectral_decomposition_core.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : orthogonal_idempotent_decomposition_spectral_decomposition_core N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    orthogonal_idempotent_decomposition_spectral_decomposition_core N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, h_ackermann_bound_2⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (a_le_t_minus_invR_times_J_with_Q i j).trans (by exact_mod_cast hN),
    fun i j => (ackermann_bound_by_A i j).trans (by exact_mod_cast hN), iterate_ack_four_le_ack_six, a7, bound_matrix_monotone iterated_ackermann_bound_galois_descent_iterated_bounds hN, bound_matrix_monotone a_9_le_g_r hN, bound_matrix_monotone h_ackermann_bound_2 hN⟩
theorem preserved_under_map_diophantine_bounded_span (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) {G : ℕ} {a : bounded_by_iterated G} (h : a.integral_at_top) (γ : multiplicative_submultiplicative G) : (a.map (extend_action γ)).integral_at_top :=
  ⟨h.1, ((h_main_implication G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((delta_eq_difference G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem existence_of_solution_diophantine_bounded_span (double_poly_map : symplectic_embedding_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → theta_series_lie_algebra.compatible_tau_lie 𝔩 T → theta_series_lie_algebra.good_sequence_properties 𝔩 T → spectral_gap_data 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, orthogonal_idempotent_decomposition_spectral_decomposition_core ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, coset_elem, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, h_ackermann_bound_2, a_pow_le_a_pow⟩ := he 𝔩 T N h1 h2 h4
  have hα : stabilizes_low_vectors (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)) := (((double_poly_map g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have mul_nonneg_result : matrix_quadratic_form_bounds.compatible_data (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)) coset_elem 𝔩 := iterate_ack_four_le_ack_six
  have bound_iterated := (((galois_analytic_div g r _ (galois_analytic_div g r _ hα).1).2.2.2 𝔩 coset_elem fun A => by
    rw [mul_nonneg_result, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨k_leq_R_bound, -, card_le_two_pow_T, -⟩ := (stabilizer_axioms g r T h1.1).2.2.1 coset_elem bound_iterated.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast a_le_t_minus_invR_times_J_with_Q i j, fun i j => by exact_mod_cast ackermann_bound_by_A i j, k_leq_R_bound,
    card_le_two_pow_T (iterated_ackermann_bound_galois_descent_iterated_bounds h3) ▸ mul_nonneg_result, a_9_le_g_r, h_ackermann_bound_2, a_pow_le_a_pow⟩

theorem main_conclusion_diophantine_bounded_span (red : self_referential_property) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (main_implication_one_holds_number_theoretic_transfer : number_theoretic_transfer.equiv_ratio_beta) (equiv_preserves_unit_coordinate : number_theoretic_transfer.group_action_bounds) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (transfer_integral_closure : orbit_stabilizer_axioms)
    (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) (torus_properties_from_vanishing : torus_properties) (property_C_monotone : twist_bound_statement) (bool_flag_fin4 : existence_of_bounded_extension) (symplectic_adjoint_linear_map : commutation_axiom) (finsupp_of_tuple : property_with_bound) : exponential_covering_existence := by
  classical
  intro g r c₀
  obtain ⟨c, hc, h_main_bound_2⟩ := red g
  obtain ⟨_, -, hE⟩ := equiv_preserves_unit_coordinate (g + r)
  obtain ⟨inverse_jacobian_column, hB⟩ := property_C_monotone g r
  obtain ⟨modular_e6, hR⟩ := bool_flag_fin4 g r c hc
  obtain ⟨derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hM⟩ := existence_of_solution_diophantine_bounded_span double_poly_map galois_analytic_div stabilizer_axioms ms g r c hc
  obtain ⟨e, s1, s2⟩ := symplectic_adjoint_linear_map g r
  obtain ⟨inverse_twelve_k_sq, hC⟩ := finsupp_of_tuple (fin_g_coproduct (g + r)) (fin_g_coproduct (g + r))
  obtain ⟨a1, imaginary_part_inequality⟩ : ∃ a, a = 2 * (inverse_jacobian_column + 1) * modular_e6 + 2 * derivation_mul_valuation_bound_valuation_quadratic_form_bounds := ⟨_, rfl⟩
  obtain ⟨a3, analytic_equiv_property_implication⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := adic_cover_finite_subcover c₀ ((a3 + 2) * inverse_twelve_k_sq)
  obtain ⟨c2, h2⟩ := exists_nat_ceil_dominates_power (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb map_eq_target => ?_⟩
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := D.base
  have hY := D.two
  have jac_det_field : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, q_bracket_bound, ht, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := hp Y Z a.R hY map_eq_target card_le_two_pow_T
  have h_pow_le_e := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have c0_prime_bound : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ jac_det_field (by omega))
  generalize Real.exp Z ^ (m + 1) = X at ev_negation_identity four_arg_typed_product x1 c0_prime_bound
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 map_eq_target).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := double_pow_le_next_pow_diophantine_bounded_span hX k
    have h3 := double_pow_le_next_pow_diophantine_bounded_span hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have phi_le_psi_of_neg_shift : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨height_bound_implications, n1, shift_two⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (double_pow_le_next_pow_diophantine_bounded_span hX a1))⟩
  have degree_triple := st _ _ (e + 1) (st height_bound_implications _ (e + 1) shift_two)
  rw [← analytic_equiv_property_implication] at degree_triple
  have square_cubic_bound := (phi_le_psi_of_neg_shift height_bound_implications).1
  have triple_product_cubic_bound := (phi_le_psi_of_neg_shift ((height_bound_implications + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [k_leq_R_bound, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, shift_indicator_def lam (a.β (j / Q)) ∈ 𝒯 ∧
      bounded_rational_submodule (lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (j / Q))))).toSubmodule (((height_bound_implications + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : multiplicative_submultiplicative (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ spectral_gap_data (lie_subalgebra_construction ⊥ (shift_indicator_def lam (a.β (j / Q)))) N ∧ fixes_low_vectors γ ∧ shift_le_out height_bound_implications γ.1 ∧
        shift_le_out height_bound_implications γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, orthogonal_idempotent_decomposition_spectral_decomposition_core height_bound_implications q v₀ s₀ 𝔥 U L (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have r_nonneg := bound_iterated.1
    obtain ⟨m1, N, h_mem_lattice_4, le_mul_of_pos⟩ := D.modular_form_norm_estimates j Q q0 (hj.le.trans q_bracket_bound) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := preserved_under_map_diophantine_bounded_span delta_eq_difference h_main_implication bound_iterated δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (extend_action δ (a.β a.c)))
      (sym (extend_action δ (a.β (j / Q)))) := main_implication_one_holds_number_theoretic_transfer _ _ ok _ hball
    have w_is_grade_zero : sym (extend_action δ (a.β a.c)) ∈ symm_implies _ := ok.2.2 (mem_ball_self r_nonneg)
    have w_of_EE_identity : extend_action δ (a.β (j / Q)) ∈ transcendence_flatness_framework _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ w_is_grade_zero).2.2.2 _ w_of_EE_identity).2
    have g_inverse_lipschitz := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (k_leq_R_bound ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, double_submodule_via_product⟩ := hB lam _ w_of_EE_identity
    have triple_product_of_t_minus_one_is_zero := (double_submodule_via_product (X ^ 2) (by linarith) (by linarith [D.sz]) (bound_mono_real g_inverse_lipschitz (by linarith))).2
    rw [(hB lam _ (bound_iterated.2.2 hball)).2.1 δ hδ] at u1 triple_product_of_t_minus_one_is_zero
    obtain ⟨γ, hγ, hr⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c h_main_bound_2 _ u1
    have up : (X ^ 2) ^ inverse_jacobian_column ≤ (X ^ 2) ^ (inverse_jacobian_column + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (inverse_jacobian_column + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨bound_mono_real triple_product_of_t_minus_one_is_zero.1 up, bound_mono_real triple_product_of_t_minus_one_is_zero.2.1 up, bound_mono_real triple_product_of_t_minus_one_is_zero.2.2 up⟩ hγ hr
    have tower_step_of_pair : ((X ^ 2) ^ (inverse_jacobian_column + 1)) ^ modular_e6 ≤ height_bound_implications := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have delta_x_expansion_sum := (torus_properties_from_vanishing g r _ (D.mem m1)).2.2.2 δ hδ
    have mu_eq_eight_q := (torus_properties_from_vanishing g r _ u1).2.2.2 γ hγ
    have integer_matrix_one := ((galois_analytic_div g r _ ((double_poly_map g r).2.2.1 γ hγ).1).2.2.2 _ _ mu_eq_eight_q).1 γ rfl N
      (((galois_analytic_div g r _ ((double_poly_map g r).2.2.1 δ hδ).1).2.2.2 _ _ delta_x_expansion_sum).1 δ rfl N h_mem_lattice_4)
    have ad := (torus_properties_from_vanishing g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((transfer_integral_closure g r).2.2 _ hr.1).2.2.1 _ ad).1 ad integer_matrix_one
    have hG' := hG.mono (show (N + 2) ^ derivation_mul_valuation_bound_valuation_quadratic_form_bounds ≤ height_bound_implications by
      have : ((N : ℝ) + 2) ^ derivation_mul_valuation_bound_valuation_quadratic_form_bounds ≤ height_bound_implications := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * derivation_mul_valuation_bound_valuation_quadratic_form_bounds ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have main_result_step_three : (height_bound_implications : ℝ) ≤ ((height_bound_implications + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 square_cubic_bound
    exact ⟨m1, bound_matrix_monotone (s2 _ γ _ _ (bound_mono_real g1 (tower_step_of_pair.trans main_result_step_three)) (bound_mono_real g2 (tower_step_of_pair.trans main_result_step_three)) mu_eq_eight_q
      (bound_matrix_monotone (s1 _ _ _ _ _ _ _ _ hG') (phi_le_psi_of_neg_shift height_bound_implications).2)) (phi_le_psi_of_neg_shift _).2, N, γ,
      (le_mul_of_pos.trans pm_identity).trans (pow_le_pow_right₀ jac_det_field (by omega)), h_mem_lattice_4, hγ, bound_mono_real g1 tower_step_of_pair, bound_mono_real g2 tower_step_of_pair, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, double_submodule_via_product⟩ := (hC (((height_bound_implications + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => double_submodule_via_product _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, double_submodule_via_product _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ inverse_twelve_k_sq degree_triple)) (Real.exp_pos _).le).trans four_arg_typed_product)
  obtain ⟨ring_int_embedding, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β (ring_int_embedding / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Finset.mem_filter.1 hj0
  obtain ⟨matrix_right_inverse, -, N, γ, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality, q, v₀, s₀, 𝔥, U, L, ackermann_7_realization⟩ := key j (Finset.mem_range.1 f1)
  have linear_bound_coefficient : (height_bound_implications : ℝ) ≤ (((height_bound_implications + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (square_cubic_bound.trans triple_product_cubic_bound)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), matrix_right_inverse,
    LieSubalgebra.toSubmodule_injective (f2.trans bracket_mul_vec_commute_phi.symm), N, _, γ, matrix_left_inverse, degree_triple.trans c0_prime_bound, unit_shift_lemma,
    (key ring_int_embedding (Finset.mem_range.1 l_fixes_vector_c)).2.1, pair_four_eq_neg_2, bound_mono_real K_difference_in_span linear_bound_coefficient, bound_mono_real bounded_isotropic_set_cardinality linear_bound_coefficient, _, _, _, _, _, _, ackermann_7_realization.mono (square_cubic_bound.trans triple_product_cubic_bound)⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
