import Proofs.diophantine_bounded_span_2
import Proofs.centralizer_exponential_bound
import Proofs.lie_ideal_group_action
import Proofs.exp_growth_bounds_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G

def matroid_structure_entropy_decomposition_determinant_4 (γ : multiplicative_submultiplicative (g + r)) (γ₀ : multiplicative_submultiplicative g) : Prop := fixes_low_vectors γ ∧ γ₀.1 = submatrix_top_left_sum_type γ.1
section
variable (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) {γ δ : multiplicative_submultiplicative (g + r)} {γ₀ δ₀ : multiplicative_submultiplicative g}
include double_poly_map
theorem matroid_structure_entropy_decomposition_determinant_4.c_vertex_element (h : matroid_structure_entropy_decomposition_determinant_4 γ γ₀) : ∃ b c, c.IsSymm ∧ omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 ((double_poly_map g r).2.2.1 γ h.1).1
  have e1 : omega_is_good γ₀.1 = γ' := by
    rw [h.2, ← (((double_poly_map g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem compatible_pair_exists (h : fixes_low_vectors γ) : ∃ γ₀, matroid_structure_entropy_decomposition_determinant_4 γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (double_poly_map g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include choice_q_H_pi_bound
theorem matroid_structure_entropy_decomposition_determinant_4.mul (h : matroid_structure_entropy_decomposition_determinant_4 γ γ₀) (h' : matroid_structure_entropy_decomposition_determinant_4 δ δ₀) : matroid_structure_entropy_decomposition_determinant_4 (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (double_poly_map g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.c_vertex_element double_poly_map
  obtain ⟨b', c', -, e'⟩ := h'.c_vertex_element double_poly_map
  change omega_is_good (γ₀ * δ₀).1 = submatrix_top_left_sum_type (omega_is_good (γ * δ).1)
  rw [theta_series_lie_algebra.int_to_rat_mul, theta_series_lie_algebra.int_to_rat_mul, e, e', (((double_poly_map g r).1 ℚ).2.2 _ ((choice_q_H_pi_bound g).2.1 γ₀).1 b c).2.1,
    (((double_poly_map g r).1 ℚ).2.2 _ (mul_mem ((choice_q_H_pi_bound g).2.1 γ₀).1 ((choice_q_H_pi_bound g).2.1 δ₀).1) _ _).1]
theorem matroid_structure_entropy_decomposition_determinant_4.action_preserves_membership (h : matroid_structure_entropy_decomposition_determinant_4 γ γ₀) : matroid_structure_entropy_decomposition_determinant_4 γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (double_poly_map g r).2.1
  obtain ⟨γ', h'⟩ := compatible_pair_exists double_poly_map ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul choice_q_H_pi_bound double_poly_map h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem matroid_structure_entropy_decomposition_determinant_4.delta_i (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (h : matroid_structure_entropy_decomposition_determinant_4 γ γ₀) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    theta_series_lie_algebra.delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (theta_series_lie_algebra.delta_i T) := by
  obtain ⟨b, c, hc, e⟩ := h.c_vertex_element double_poly_map
  obtain ⟨z0, span_inclusion, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have e1 := ((ad_J_is_idempotent_cubed g r).2.1 (theta_series_lie_algebra.delta_i T) hT.2 (abs_ev T) _ span_inclusion).2.2.2.2 _ ((choice_q_H_pi_bound g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (choice_q_H_pi_bound (g + r)).1, ← (choice_q_H_pi_bound g).1] at e1
  rw [e1]
  ext i j
  simp [theta_series_lie_algebra.delta_i, scaled_y0]
theorem eval_gamma_decomposition (galois_division_valuation : complex_conjugation_axioms) (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    multiplicative_action_instance δ.1 T ∈ extended_siegel_domain g r ∧ multiplicative_action_instance (γ * δ).1 T = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 T) := by
  obtain ⟨a, -, b⟩ := (galois_division_valuation g r T hT).2.2.2 _ ((double_poly_map g r).2.2.1 δ h').1
  rw [(choice_q_H_pi_bound (g + r)).1, (choice_q_H_pi_bound (g + r)).1, (choice_q_H_pi_bound (g + r)).1, theta_series_lie_algebra.int_to_rat_mul]
  exact ⟨a, b _ ((double_poly_map g r).2.2.1 γ h).1⟩
theorem lie_bracket_action_transfer (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (h : fixes_low_vectors γ) {𝔩 coset_elem : Lie (g + r)} (c : matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) 𝔩 coset_elem) {T : triplet_structure (g + r)} (a : theta_series_lie_algebra.good_sequence_properties 𝔩 T) :
    theta_series_lie_algebra.good_sequence_properties coset_elem (multiplicative_action_instance γ.1 T) := by
  rw [(choice_q_H_pi_bound (g + r)).1]
  exact (((galois_analytic_div g r _ ((double_poly_map g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem bounding_constant_lower_bounds (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(number_theoretic_transfer.dvr_uniformizer_order.le_exp_lie_algebra_norm_bounds 2).trans (Real.exp_le_exp.2 (by linarith)), (number_theoretic_transfer.dvr_uniformizer_order.le_exp_lie_algebra_norm_bounds C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact number_theoretic_transfer.dvr_uniformizer_order.le_exp_lie_algebra_norm_bounds _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem main_theorem_under_opaque_hypotheses (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (equiv_preserves_unit_coordinate : number_theoretic_transfer.group_action_bounds) (ch : number_theoretic_transfer.arc_relation_property) (prop : number_theoretic_transfer.transfer_carlson_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (torus_properties_from_vanishing : torus_properties) (property_C_monotone : twist_bound_statement) (fix : unique_fixed_point_nearby) (adm : membership_characterization_diophantine_bounded_span) (c1 : zero_sum_existence) (c2 : main_rank_bound) (main_conclusion_diophantine_bounded_span : exponential_covering_existence) (opaque_transitive_lie_membership_conclusion : h_apply_property_8) :
    main_theorem_statement_diophantine_bounded_span := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := equiv_preserves_unit_coordinate g
  obtain ⟨_, -, h_k_exists_3⟩ := equiv_preserves_unit_coordinate (g + r)
  obtain ⟨inverse_jacobian_column, hB⟩ := property_C_monotone g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨combined_param, hA⟩ := main_conclusion_diophantine_bounded_span g r c₀
  obtain ⟨c, hc⟩ := number_theoretic_transfer.dvr_uniformizer_order.exp_dominates_polynomial_times_exp (((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) combined_param
  refine ⟨c * combined_param, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  have hY := D.two
  obtain ⟨map_eq_target, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, cubic_diophantine_bound_for_helper_fn⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb map_eq_target
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_remainder_bound_4, N, N', γ, hN, hN', h_intro_97, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := cubic_diophantine_bound_for_helper_fn t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_intro_97, h_remainder_bound_4 ▸ hSp,
    opaque_transitive_lie_membership_conclusion g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_theta_param, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have two_pow_k_bound : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (number_theoretic_transfer.dvr_uniformizer_order.two_pow_n_le_exp_n_algebraic_number_theory_minkowski k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ combined_param := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ combined_param + (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := bounding_constant_lower_bounds C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY two_pow_k_bound hN' eB
  obtain ⟨n, n1, shift_two⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (inverse_jacobian_column + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ combined_param + (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ combined_param + (C + Fintype.card (fin_g_coproduct (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le two_pow_k_bound (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (inverse_jacobian_column + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (inverse_jacobian_column + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum two_pow_k_bound hN' hW hP
  have x1 : B ≤ B ^ (inverse_jacobian_column + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have c0_prime_bound : C * B ^ inverse_jacobian_column * 1 ≤ B ^ (inverse_jacobian_column + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right k_leq_R_bound (by positivity)
  have n0_times_c0_cubed_bound : B ^ inverse_jacobian_column ≤ B ^ (inverse_jacobian_column + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have submatrix_2 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (inverse_jacobian_column + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans shift_two
  obtain ⟨γ₀, p0⟩ := compatible_pair_exists double_poly_map hγ
  obtain ⟨δ₀, p1⟩ := compatible_pair_exists double_poly_map hδ
  have pp := p0.mul choice_q_H_pi_bound double_poly_map p1
  have main_hypotheses_conjunction_holds_q_submodule_and_formal_series : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ transcendence_flatness_framework (g + r) := fun t ht =>
    h_theta_param.2.2 (closedBall_subset_ball (by linarith [h_theta_param.1]) ht)
  have w_is_grade_zero := h_theta_param.2.2 (mem_ball_self h_theta_param.1)
  have left_kernel_of_one_minus_eps : shift_le_out (Fintype.card (fin_g_coproduct (g + r)) * (Fintype.card (fin_g_coproduct (g + r)) * (N' * Real.exp Y) * N'))
      (upper_to_real_block (extend_action (γ * δ) (a.β a.c))) := by
    rw [((delta_eq_difference _).2.2.2 δ _ w_is_grade_zero).2.2.2 γ, ((h_main_implication _).2.2 γ).2 _ ((delta_eq_difference _).2.2.2 δ _ w_is_grade_zero).2.1, hc0]
    exact mul_closed_in (mul_closed_in (entrywise_bound_int_cast_iff.2 g1) hb) (entrywise_bound_int_cast_iff.2 g2)
  have z0 : ∀ t ∈ P, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (multiplicative_action_instance (γ * δ).1 (shift_indicator_def lam (a.β t₀)))) (multiplicative_action_instance (γ * δ).1 (shift_indicator_def lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := cubic_diophantine_bound_for_helper_fn t ht
    obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation hγ hδ (D.mem a1)
    obtain ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation hγ hδ (D.mem hT₀)
    rw [a_le_t_minus_invR_times_J_with_Q, iterate_ack_four_le_ack_six]
    exact lie_bracket_action_transfer choice_q_H_pi_bound double_poly_map galois_analytic_div hγ ((torus_properties_from_vanishing g r _ ackermann_bound_by_A).2.2.2 γ hγ) (by rw [h_remainder_bound_4, ← a2]; exact (torus_properties_from_vanishing g r _ a3).1)
  rw [← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp left_kernel_of_one_minus_eps z0 hG
  generalize γ₀ * δ₀ = infinite_place_coefficient_data at pp
  have pc : ∀ ω, matroid_structure_entropy_decomposition_determinant_4 (conjugated_representation κ ρ ω) (conjugated_representation infinite_place_coefficient_data π ω) := fun ω => (pp.mul choice_q_H_pi_bound double_poly_map (D.h_fixes_low_vectors ω)).mul choice_q_H_pi_bound double_poly_map (pp.action_preserves_membership choice_q_H_pi_bound double_poly_map)
  have idempotent_commutes_with_a : ∀ ω, multiplicative_action_instance (conjugated_representation κ ρ ω).1 (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀))) = multiplicative_action_instance κ.1 (multiplicative_action_instance (ρ ω).1 (shift_indicator_def lam (a.β t₀))) := fun ω => by
    rw [← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation (pc ω).1 pp.1 (D.mem hT₀)).2, ← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation pp.1 (D.h_fixes_low_vectors ω).1 (D.mem hT₀)).2,
      number_theoretic_transfer.conjugation_formula_number_theoretic_transfer, inv_mul_cancel_right]
  have integrality_adjoint_kernel : ∀ w ∈ transcendence_flatness_framework (g + r), Eqv (3 * 2 ^ k') (sym (extend_action κ (a.β a.c))) (sym w) → galois_sum_bound_prop (B ^ inverse_jacobian_column) (shift_indicator_def lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B bound_iterated (D.sz.trans card_le_two_pow_T) (bound_mono_real
      ((((h_k_exists_3 _ ((delta_eq_difference _).2.2.2 κ _ w_is_grade_zero).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ left_kernel_of_one_minus_eps) le_two_pow_T)⟩
  have up : ∀ T : triplet_structure (g + r), galois_sum_bound_prop (B ^ inverse_jacobian_column) T → galois_sum_bound_prop (B ^ (inverse_jacobian_column + 1)) T := fun T h =>
    ⟨h.1, bound_mono_real h.2.1 n0_times_c0_cubed_bound, bound_mono_real h.2.2.1 n0_times_c0_cubed_bound, bound_mono_real h.2.2.2.1 n0_times_c0_cubed_bound, bound_mono_real h.2.2.2.2 n0_times_c0_cubed_bound⟩
  have conditional_diff : ∀ i j, Differentiable ℂ fun w : upper_triangle_function (g + r) => shift_indicator_def lam w i j := fun i j => by
    have : Differentiable ℂ fun w : upper_triangle_function (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have adic_complete_add_hom_zero : ∀ ω, sub_module_closure_inductive A (c₁ + 1) ω → galois_sum_bound_prop (B ^ inverse_jacobian_column) (multiplicative_action_instance (conjugated_representation κ ρ ω).1 (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀)))) ∧
      divisibility_at_point (lie_subalgebra_construction ⊥ (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀)))) (B ^ (inverse_jacobian_column + 1)) ((1 / 4) ^ n)
        (multiplicative_action_instance (conjugated_representation κ ρ ω).1 (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_theta_param).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, cancellation_mod_three⟩ := ((ch _ k' a h_theta_param).1 _ s1).2.2 _ _ ((h_main_implication _).2.2 κ).1 fun v boolean_component_weight => ((delta_eq_difference _).2.2.2 κ v boolean_component_weight).2.1
    have w_of_EE_identity := ((delta_eq_difference _).2.2.2 (ρ ω) _ (main_hypotheses_conjunction_holds_q_submodule_and_formal_series t₀ hball)).2.1
    rw [idempotent_commutes_with_a, ← (hB lam _ (main_hypotheses_conjunction_holds_q_submodule_and_formal_series t₀ hball)).2.1 _ (D.h_fixes_low_vectors ω).1, ← (hB lam _ w_of_EE_identity).2.1 κ pp.1]
    have existence_bound_nat_param := integrality_adjoint_kernel _ ((delta_eq_difference _).2.2.2 κ _ w_of_EE_identity).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) cancellation_mod_three
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨existence_bound_nat_param, up _ existence_bound_nat_param, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (shift_indicator_def lam w)) M P s2 (hF _ conditional_diff) cancellation_mod_three
      (fun w hw he => hM _ (up _ (integrality_adjoint_kernel w hw he))) (fun t ht => ⟨(cubic_diophantine_bound_for_helper_fn t ht).1, h0 _ (by
        rw [number_theoretic_transfer.map_beta_commutes_with_evaluation, (hB lam _ (main_hypotheses_conjunction_holds_q_submodule_and_formal_series t (cubic_diophantine_bound_for_helper_fn t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, sub_module_closure_inductive A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (adic_complete_add_hom_zero 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, gl_rep_one] at v1
  have s0 : theta_series_lie_algebra.delta_i (multiplicative_action_instance κ.1 (shift_indicator_def lam (a.β t₀))) ∈ symm_implies g := v1.1.right
  have F := number_theoretic_transfer.conjugated_family_preserves_structure choice_q_H_pi_bound D.pure fun _ => infinite_place_coefficient_data
  have hm : ∀ T ∈ 𝒯, (fun _ => theta_series_lie_algebra.delta_i (multiplicative_action_instance κ.1 T)) ∈ number_theoretic_transfer.map_submodule_by_linear (fun _ => infinite_place_coefficient_data) '' ((fun T _ => theta_series_lie_algebra.delta_i T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.delta_i choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (conjugated_representation κ ρ) (conjugated_representation infinite_place_coefficient_data π) _ A _ _ N' 𝔥 _ _ F D.gen (bound_iterated.trans x1) (block_matrix_assembly.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (adic_complete_add_hom_zero ω (wd ω hω)).1
      have a3 : theta_series_lie_algebra.delta_i _ ∈ symm_implies g := a1.2
      rw [(pc ω).delta_i choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed v1.1] at a2 a3
      have a_le_t_minus_invR_times_J_with_Q := (hE _ s0).1 (conjugated_representation infinite_place_coefficient_data π ω)
      exact ⟨entrywise_bound_int_cast_iff.1 (bound_mono_real (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (a_le_t_minus_invR_times_J_with_Q x).le) c0_prime_bound),
        entrywise_bound_int_cast_iff.1 (bound_mono_real (((hE _ a3).2.2.2 _ s0).1 _ 1 (coord_is_special ℝ (conjugated_representation infinite_place_coefficient_data π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← a_le_t_minus_invR_times_J_with_Q, Matrix.mulVec_mulVec, gamma_matrix_norm_inverse_right, Matrix.one_mulVec]) c0_prime_bound)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).delta_i choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed v1.1) (fun ω ⟨L, a1, a2⟩ => (adic_complete_add_hom_zero ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (submatrix_2 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (bound_iterated.trans x1) (block_matrix_assembly.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (adic_complete_add_hom_zero ω (wd ω hω)).2
    (by rw [idempotent_commutes_with_a]; exact pu _ (hm _ (D.lift_matrix_invariance ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.lift_matrix_invariance ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact commutes_with_span hx (pu τ hτ).2.2) (by positivity) (submatrix_2 _ (Nat.le_add_left _ _))
  have a2 := lie_bracket_action_transfer choice_q_H_pi_bound double_poly_map galois_analytic_div (pp.action_preserves_membership choice_q_H_pi_bound double_poly_map).1 (divisibility_symmetry κ ((torus_properties_from_vanishing g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [idempotent_commutes_with_a, ← (eval_gamma_decomposition choice_q_H_pi_bound double_poly_map galois_division_valuation (pp.action_preserves_membership choice_q_H_pi_bound double_poly_map).1 pp.1 (D.mem (D.lift_matrix_invariance ω _ hT₀))).2, inv_mul_cancel, gl_rep_one] at a2

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
