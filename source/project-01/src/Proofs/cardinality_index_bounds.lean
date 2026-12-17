module

public import Proofs.invariant_bounds_estimates

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg P g)
include h

section
variable (ε ψ cn)

theorem card_bound_b_plus_g_p : le_pow_two (card (P.bundle k ε ψ cn).height_pi_product) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.power_sum_product_bound.H.up.mul h.power_sum_product_bound.π.up
theorem card_bound_g_R_plus_2 : le_pow_two (card (P.bundle k ε ψ cn).triple_coproduct_type) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change le_pow_two (P.quadratic_fourier_condition + (P.poly_roots_set + P.hermitian_bilinear_form_pure)) _
  choice_macro h
  ad_iterate_step_membership h
omit h in
theorem card_equals_H_pi_2pow_l : card (P.bundle k ε ψ cn).simultaneous_diagonalization_data = P.H * (P.π * 2 ^ P.l) := by simp
theorem card_bound_omega_10zeta : le_pow_two (card (P.bundle k ε ψ cn).simultaneous_diagonalization_data) (g.Ω + 10 * g.ζ) := by
  rw [card_equals_H_pi_2pow_l]
  h_macro h
  ad_iterate_step_membership h
theorem card_bound_omega_9zeta_nu : ge_pow_two (card (P.bundle k ε ψ cn).simultaneous_diagonalization_data) (g.Ω + 9 * g.ζ + g.ν) := by
  have : ge_pow_two P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.power_sum_product_bound.H, ← pow_succ, Nat.sub_add_cancel (by eval_at_s_eq_eval_at_t_plus_offset h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold ge_pow_two
    omega
  rw [card_equals_H_pi_2pow_l]
  choice_macro h
  macro_name_2 h
theorem card_bound_omega_11zeta : le_pow_two (card (P.bundle k ε ψ cn).place_type_measure_minkowski_constructions) (g.Ω + 11 * g.ζ) := by
  have e : card (P.bundle k ε ψ cn).place_type_measure_minkowski_constructions = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.hermitian_bilinear_form_pure) := by simp
  rw [e]
  choice_macro h
  ad_iterate_step_membership h
theorem card_bound_p_2tau : le_pow_two (card (P.bundle k ε ψ cn).integral_valuation_lift) (g.p + 2 * g.τ) := by
  have e : card (P.bundle k ε ψ cn).integral_valuation_lift = card P.W_x_T_l * card (P.instance_problem_instance_parameters_2 k) +
      (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.poly_roots_set * 2 + P.hermitian_bilinear_form_pure)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.W_x_T_l, Fintype.card_prod (P.bundle k ε ψ cn).bounded_valuation_growth,
      Fintype.card_prod (Fin P.poly_roots_set), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  macro_name h
  ad_iterate_step_membership h
end

omit h in
theorem lt_2 : P.total_index_bound k < P.r k pair_four_eq_neg := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem H_j_equals_h {j : ℕ} (hj : P.total_index_bound k ≤ j) : (P.dual_basis_structure_galois_valuation_descent k).H j = P.h := by
  have : P.i₁ k ≤ P.total_index_bound k := Nat.le_add_right ..
  simp only [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent]
  split_ifs <;> omega

theorem height_bound_strictly_less_than_two_pow (j : ℕ) : (P.dual_basis_structure_galois_valuation_descent k).H j < 2 ^ P.w := by
  simp only [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent]
  h_macro h
  split_ifs <;> ad_mul_vec_mem_iff h

omit h in
theorem coefficient_abs_bound_choice_cardinality_bounds_2 (d : ℕ) (v : Fin (d + 1) → F) : |(sign_type_with_integer d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.fin_function_fin_equiv_combinatorics v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.encode_lt_two_pow v
  rw [sign_type_with_integer, abs_le]
  push_cast
  omega

theorem bounded_function_property {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.define_val_composition k pair_four_eq_neg φ).density_condition_good_points_density P.D 0 (P.r k pair_four_eq_neg) :=
  (Val.bounded_by hφ (Nat.zero_le _) le_rfl).G_sum
    (Val.bounded_by (fun v => h.power_sum_product_bound.D ▸ coefficient_abs_bound_choice_cardinality_bounds_2 P.d v) le_rfl ((Nat.zero_add _).trans_le lt_2))

theorem card_times_exponential_bound (φ) : card (P.define_val_composition k pair_four_eq_neg φ).character_type * 2 ^ (P.define_val_composition k pair_four_eq_neg φ).a ≤ 2 ^ P.local_pairing_log := by
  have main_construction_lemma : card (P.define_val_composition k pair_four_eq_neg φ).character_type = P.r k pair_four_eq_neg := by
    change card (Fin ((P.H + 1) * (P.p k pair_four_eq_neg).poly_range_in_domain) ⊕ Fin (P.total_index_bound k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, automorphic_data_axioms.r]
  refine le_of_log_le_log ((main_construction_lemma ▸ h.choice_r_bound).mul (.two_pow_le_T _)) (.two_pow_le_T _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.local_pairing_log]
  choice_macro h
  ad_mul_vec_mem_iff h

theorem adjoin_matrix_fixed_vector_property : le_pow_two (P.h / P.D) (g.Ω + P.T) := (h.P_head_adjoin_fixed_vector_at_bound.map_div_2 h.power_sum_product_bound.D.lo).mono (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem adjoin_matrix_fixed_vector_local_pairing_log_74zeta : le_pow_two P.local_pairing_log (74 * g.ζ) := h.lin.local_pairing_log ▸ h.power_sum_product_bound.kt.up
theorem adjoin_matrix_fixed_vector_two_pow_local_pairing_log_omega : le_pow_two (2 ^ P.local_pairing_log) g.Ω := (le_pow_two.two_pow_le_T _).mono (by have := h.sc.kt; eval_at_s_eq_eval_at_t_plus_offset h)
theorem adjoin_matrix_fixed_vector_P_w_tau_plus_nu : le_pow_two P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  h_macro h
  ad_iterate_step_membership h

section
variable (ε ψ cn)

local macro "term_hshfdi" : tactic => `(tactic|
  (macro_name h
   have := h.card_bound_b_plus_g_p ε ψ cn; have := h.card_bound_g_R_plus_2 ε ψ cn; have := h.card_bound_omega_10zeta ε ψ cn; have := h.card_bound_omega_11zeta ε ψ cn
   have := h.card_bound_p_2tau ε ψ cn; have := h.adjoin_matrix_fixed_vector_property; have := h.adjoin_matrix_fixed_vector_local_pairing_log_74zeta; have := h.adjoin_matrix_fixed_vector_two_pow_local_pairing_log_omega; have := h.adjoin_matrix_fixed_vector_P_w_tau_plus_nu
   have := h.adjoin_fixed_vector_bound_on_pre_k_S; have := h.choice_bound_pre_k_cm_component; have := h.adjoin_fixed_vector_bound_on_p_k_cm; have := h.adjoin_fixed_vector_bound_on_p_k_s; have := h.choice_alpha_bound; have := h.choice_r_bound))

theorem polynomial_bound_choice_cardinality_bounds : (P.k₀ + (P.H + 1) * (card (P.bundle k ε ψ cn).integral_valuation_lift + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.bundle k ε ψ cn).height_pi_product + 1)) * P.T ^ 5 ≤ P.witt_index_inr_inr_inr_inl := by
  term_hshfdi
  ad_mul_vec_mem_iff h
theorem S_of_p_k_leq_cardinality_of : (P.p k pair_four_eq_neg).S ≤ card (P.bundle k ε ψ cn).simultaneous_diagonalization_data := le_of_log_le_log h.choice_S_bound (h.card_bound_omega_9zeta_nu ε ψ cn) (by omega)
theorem composite_polynomial_bound : 20 * P.witt_index_inr_inr_inr_inl * P.T ^ 4 + (P.H + 1) * ((P.p k pair_four_eq_neg).s + card (P.bundle k ε ψ cn).simultaneous_diagonalization_data) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.bundle k ε ψ cn).height_pi_product +
      (P.l + 2) * card (P.bundle k ε ψ cn).triple_coproduct_type) ≤ P.eta_to_fourth := by
  term_hshfdi
  ad_mul_vec_mem_iff h
theorem exponential_bound_lt_two_pow_w : (10 ^ 5 * (P.eta_to_fourth + 2 ^ P.local_pairing_log) * (P.local_pairing_log + 1) ^ 3 + 1) * 2 ^ (P.local_pairing_log + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.adjoin_matrix_fixed_vector_local_pairing_log_74zeta; have := h.adjoin_matrix_fixed_vector_two_pow_local_pairing_log_omega
  choice_macro h
  apply lt_of_log_lt_log
  · mono_tactic
  · h_proximity_mono
  · clear * - h kt
    eval_at_s_eq_eval_at_t_plus_offset h
theorem composite_bound_le_y : 10 ^ 7 * (10 ^ 5 * (P.eta_to_fourth + 2 ^ P.local_pairing_log) * (P.local_pairing_log + 1) ^ 4 +
    P.r k pair_four_eq_neg * (P.T + P.r k pair_four_eq_neg + 1) * (P.w + P.r k pair_four_eq_neg + 1) + P.h₀ + card (P.bundle k ε ψ cn).place_type_measure_minkowski_constructions + P.T) ≤ P.y := by
  term_hshfdi
  ad_mul_vec_mem_iff h
theorem quadratic_bound_choice_cardinality_bounds : 3 * P.witt_index_inr_inr_inr_inl * P.T ^ 2 + (P.H + 1) * (P.p k pair_four_eq_neg).α + P.T ≤ 2 ^ (P.l + 1) * P.hermitian_bilinear_form_pure := by
  have := h.choice_alpha_bound
  h_macro h
  ad_mul_vec_mem_iff h
theorem h_over_D_plus_one_le_c1 : P.h / P.D + 1 ≤ P.c₁ := le_of_log_le_log (h.adjoin_matrix_fixed_vector_property.add .one_2) h.power_sum_product_bound.c₁.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem cardinality_times_exponential_le_g : (P.k₀ + card (P.bundle k ε ψ cn).triple_coproduct_type * 2 ^ (P.l + 1) + card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  term_hshfdi
  ad_mul_vec_mem_iff h
theorem card_bound_le_m1 : card P.W_x_T_l * (card (P.instance_problem_instance_parameters_3 k) * 2 ^ (P.l + 1) + P.y_two_alt k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem h_plus_three_mul_le_c : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  h_macro h
  ad_mul_vec_mem_iff h
theorem pre_degree_bound_le_m3 : ((P.pre k).S + (P.pre k).cm + (P.p k pair_four_eq_neg).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.adjoin_fixed_vector_bound_on_pre_k_S; have := h.choice_bound_pre_k_cm_component; have := h.adjoin_fixed_vector_bound_on_p_k_cm; have := h.adjoin_matrix_fixed_vector_property
  choice_macro h
  ad_mul_vec_mem_iff h
theorem h_plus_four_mul_le_h : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : ge_pow_two P.h (g.Ω + 22 * g.ζ + P.T) := (h.power_sum_product_bound.h₀.lo.mul (.two_pow_le_T _)).Le_antitone (h.h ▸ Nat.le_succ _)
  h_macro h
  ad_mul_vec_mem_iff h
theorem r_times_exp_le_two_pow_s : 64 * P.r k pair_four_eq_neg * 2 ^ (card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine le_of_log_le_log (((le_pow_two.le_of_le_x _ : le_pow_two 64 64).mul h.choice_r_bound).mul (.two_pow_le_T _)) (.two_pow_le_T _) ?_
  term_hshfdi
  ad_mul_vec_mem_iff h
theorem complex_exp_bound_lt_delta : 4 * P.r k pair_four_eq_neg * (2 * (P.D * P.h) + 1) ^ P.r k pair_four_eq_neg *
    2 ^ ((P.k₀ + card (P.bundle k ε ψ cn).triple_coproduct_type * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k pair_four_eq_neg + card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  term_hshfdi
  have range : le_pow_two (2 * (P.D * P.h) + 1) P.w := by ad_iterate_step_membership h
  have count : le_pow_two (P.h + P.r k pair_four_eq_neg + card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l * 2 ^ P.T + 9) P.w := by ad_iterate_step_membership h
  refine lt_of_log_lt_log (((((le_pow_two.le_of_le_x _ : le_pow_two 4 4).mul h.choice_r_bound).mul (range.pow _)).mul (.two_pow_le_T _)).mul count) (.two_pow_le_T _) ?_
  ad_mul_vec_mem_iff h
end

theorem main_choice_construction (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : complex_constraint_structure (P.bundle k ε ψ cn) (P.define_val_composition k pair_four_eq_neg φ) (P.dual_basis_structure_galois_valuation_descent k) (P.p k pair_four_eq_neg) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k pair_four_eq_neg) P.h P.h₀ P.witt_index_inr_inr_inr_inl (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.y_two_alt k)
    P.g P.m₁ P.m₃ P.local_pairing_log P.w P.eta_to_fourth where
  hr := rfl
  hh := h.h
  H0 := by simp [automorphic_data_axioms.dual_basis_structure_galois_valuation_descent]
  H1 := H_j_equals_h le_rfl
  H2 := H_j_equals_h (Nat.le_sub_one_of_lt lt_2)
  Hw := h.height_bound_strictly_less_than_two_pow
  ok := h.bounded_function_property hφ
  box_power := h.card_times_exponential_bound φ
  box_scalar_multiple := lt_of_log_lt_log (le_pow_two.computable_binary_composition_computable_function_closure_5.mul h.power_sum_product_bound.D.up) (.two_pow_le_T _) (by have := h.sc.kt; eval_at_s_eq_eval_at_t_plus_offset h)
  cells := h.height_plus_one_le_two_pow_bit
  spec_condition_a := h.spec_condition_a
  block_count_from_fintype := h.bit_length_le_threshold
  x1 := h.polynomial_bound_choice_cardinality_bounds ε ψ cn
  C0prime_lower_bound := h.bound_le_two_pow_threshold
  faces := h.S_of_p_k_leq_cardinality_of ε ψ cn
  size := h.composite_polynomial_bound ε ψ cn
  period_matrix_col0 := h.exponential_bound_lt_two_pow_w
  multivariate_eval := h.composite_bound_le_y ε ψ cn
  constraint_bound := h.quadratic_bound_choice_cardinality_bounds
  c1 := h.h_over_D_plus_one_le_c1
  g1 := h.cardinality_times_exponential_le_g ε ψ cn
  card_bound_2 := h.card_bound_le_m1
  constraint_bound_2 := h.h_plus_three_mul_le_c
  m3_upper_bound := h.pre_degree_bound_le_m3
  h_bound_104 := h.h_plus_four_mul_le_h
  acc := h.r_times_exp_le_two_pow_s ε ψ cn
  modified_energy_functional := h.complex_exp_bound_lt_delta ε ψ cn

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
