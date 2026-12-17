module
public import Proofs.parameter_inequality_bounds_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

section
variable (ε ψ cn)

theorem card_bound_first_component_choice_cardinality_bounds : p_adic_field_data (card (P.bundle k ε ψ cn).height_pi_product) (P.b + g.p) := by
  simp only [complex_structure_circuit_complexity_encoding.height_pi_product, Fintype.card_prod, Fintype.card_fin]
  exact p_adic_field_data.mul h.nat_poly_bound_growth_bound_predicates.H.up h.nat_poly_bound_growth_bound_predicates.π.up
theorem card_bound_second_component_choice_cardinality_bounds : p_adic_field_data (card (P.bundle k ε ψ cn).triple_coproduct_type) (g.R + 2) := by
  simp only [complex_structure_circuit_complexity_encoding.triple_coproduct_type, Fintype.card_sum, Fintype.card_fin]
  exact (p_adic_field_data.add h.nat_poly_bound_growth_bound_predicates.cubic_rational_function_identity.up (p_adic_field_data.add h.nat_poly_bound_growth_bound_predicates.triangular_group_structure.up h.nat_poly_bound_growth_bound_predicates.semiconj_map.up)).mono (by omega)
omit h in
theorem card_exact_formula : card (P.bundle k ε ψ cn).idempotent_projection_properties = P.H * (P.π * 2 ^ P.l) := by
  simp only [complex_structure_circuit_complexity_encoding.idempotent_projection_properties, Fintype.card_prod, Fintype.card_fin, card_eq_two_pow_choice_cardinality_bounds]
theorem card_bound_omega_10zeta : p_adic_field_data (card (P.bundle k ε ψ cn).idempotent_projection_properties) (g.Ω + 10 * g.ζ) := by
  rw [card_exact_formula]
  h_macro h
  ad_iterate_step_membership h
theorem card_bound_combined : covering_condition_weight_decomposition_proximity (card (P.bundle k ε ψ cn).idempotent_projection_properties) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [card_exact_formula]
  h_macro h
  have hb : covering_condition_weight_decomposition_proximity P.H (P.b - 1) := by
    have := h.nat_poly_bound_growth_bound_predicates.H
    unfold eq_pow_two at this; unfold covering_condition_weight_decomposition_proximity
    have hb1 : 1 ≤ P.b := by nonneg_pairing_implies_vh h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  macro_name_2 h
theorem card_bound_omega_plus_11zeta : p_adic_field_data (card (P.bundle k ε ψ cn).transcendental_witness) (g.Ω + 11 * g.ζ) := by
  simp only [complex_structure_circuit_complexity_encoding.transcendental_witness, complex_structure_circuit_complexity_encoding.height_pi_product, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_eq_two_pow_choice_cardinality_bounds]
  h_macro h
  ad_iterate_step_membership h
theorem card_bound_p_plus_2tau : p_adic_field_data (card (P.bundle k ε ψ cn).centralizing_element) (g.p + 2 * g.τ) := by
  rw [show card (P.bundle k ε ψ cn).centralizing_element = card P.W_x_T_l * card (P.instance_problem_instance_parameters_2 k) + (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) +
      (P.π + (P.cubic_rational_function_identity + (P.triangular_group_structure * 2 + P.semiconj_map)))) * (2 + (P.T + P.T)) by
    simp only [complex_structure_circuit_complexity_encoding.centralizing_element, complex_structure_circuit_complexity_encoding.integral_matrix, complex_structure_circuit_complexity_encoding.hensel_lift_structure, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  macro_name h
  ad_iterate_step_membership h
end

omit h in
theorem threshold_lt_rank : P.total_index_bound k < P.r k pair_four_eq_neg_2 := by
  unfold automorphic_data_axioms.r; omega

omit h in
theorem H_constant_above_threshold {j : ℕ} (hj : P.total_index_bound k ≤ j) : (P.period_domain_seminorm_axiom_bundle k).H j = P.h := by
  simp only [automorphic_data_axioms.period_domain_seminorm_axiom_bundle, automorphic_data_axioms.total_index_bound, automorphic_data_axioms.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]

theorem H_lt_two_pow_w (j : ℕ) : (P.period_domain_seminorm_axiom_bundle k).H j < 2 ^ P.w := by
  simp only [automorphic_data_axioms.period_domain_seminorm_axiom_bundle]
  h_macro h
  split_ifs
  · ad_mul_vec_mem_iff h
  · ad_mul_vec_mem_iff h
  · ad_mul_vec_mem_iff h
  · ad_mul_vec_mem_iff h

omit h in
theorem coefficient_abs_bound_choice_cardinality_bounds_3 (d : ℕ) (v : Fin (d + 1) → F) : |(sign_type_with_integer d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [sign_type_with_integer]
  have h1 := Comp.encoding_bounded_by_power v
  rw [pow_succ] at h1
  have h2 : ((Comp.approx_norm v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.approx_norm v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem bounded_phi_satisfies_condition {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.define_val_composition k pair_four_eq_neg_2 φ).base_change_data P.D 0 (P.r k pair_four_eq_neg_2) := by
  apply Val.base_change_data.height_sum_le_bounded_arithmetic_instances_3
  · exact Val.val_bound_widening hφ (Nat.zero_le _) (by unfold automorphic_data_axioms.r; omega)
  · refine Val.val_bound_widening (fun v => (coefficient_abs_bound_choice_cardinality_bounds_3 _ v).trans ?_) le_rfl (by unfold automorphic_data_axioms.r; omega)
    exact_mod_cast (le_of_eq (h.nat_poly_bound_growth_bound_predicates.D : P.D = 2 ^ P.d).symm)

theorem card_times_pow_le_two_pow (φ) : card (P.define_val_composition k pair_four_eq_neg_2 φ).full_partition_conditions * 2 ^ (P.define_val_composition k pair_four_eq_neg_2 φ).a ≤ 2 ^ P.sign_form := by
  have hr : card (P.define_val_composition k pair_four_eq_neg_2 φ).full_partition_conditions = P.r k pair_four_eq_neg_2 := by
    show card (Fin ((P.H + 1) * (P.p k pair_four_eq_neg_2).term_soudpy) ⊕ Fin (P.total_index_bound k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, automorphic_data_axioms.r]; omega
  rw [hr]
  show P.r k pair_four_eq_neg_2 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.sign_form
  calc P.r k pair_four_eq_neg_2 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.choice_bound_r_component
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.sign_form := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.sign_form]
  h_macro h
  ad_mul_vec_mem_iff h

theorem h_over_D_bound : p_adic_field_data (P.h / P.D) (g.Ω + P.T) := by
  h_macro h
  have := h.nat_poly_bound_growth_bound_predicates.D.lo
  ad_iterate_step_membership h
theorem bound_74zeta : p_adic_field_data P.sign_form (74 * g.ζ) := by
  rw [h.lin.sign_form]; exact h.nat_poly_bound_growth_bound_predicates.kt.up
theorem two_pow_bound_omega : p_adic_field_data (2 ^ P.sign_form) g.Ω := by
  apply (p_adic_field_data.is_pow_two_of_pow _).mono
  rw [h.lin.sign_form]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem w_bound_tau_plus_nu : p_adic_field_data P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (p_adic_field_data.mul (p_adic_field_data.Le_antitone (p_adic_field_data.is_pow_two_of_pow 2) (by norm_num : 3 ≤ 2 ^ 2)) h.choice_T_tau_plus_16).mono (by have := h.sc.order.1; omega)

section
variable (ε ψ cn)

local macro "term_taqdjf" : tactic => `(tactic|
  (macro_name h
   have := h.card_bound_first_component_choice_cardinality_bounds ε ψ cn; have := h.card_bound_second_component_choice_cardinality_bounds ε ψ cn; have := h.card_bound_omega_10zeta ε ψ cn; have := h.card_bound_omega_plus_11zeta ε ψ cn
   have := h.card_bound_p_plus_2tau ε ψ cn; have := h.h_over_D_bound; have := h.bound_74zeta; have := h.two_pow_bound_omega; have := h.w_bound_tau_plus_nu
   have := h.choice_pre_S_le_pow_two; have := h.choice_pre_cm_le_pow_two; have := h.choice_bound_cm_component; have := h.choice_bound_s_component; have := h.choice_bound_alpha_component; have := h.choice_bound_r_component))

theorem polynomial_bound_choice_cardinality_bounds : (P.k₀ + (P.H + 1) * (card (P.bundle k ε ψ cn).centralizing_element + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.bundle k ε ψ cn).height_pi_product + 1)) * P.T ^ 5 ≤ P.witt_index_inr_inr_inr_inl := by
  term_taqdjf
  ad_mul_vec_mem_iff h
theorem composite_polynomial_bound : 20 * P.witt_index_inr_inr_inr_inl * P.T ^ 4 + (P.H + 1) * ((P.p k pair_four_eq_neg_2).s + card (P.bundle k ε ψ cn).idempotent_projection_properties) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.bundle k ε ψ cn).height_pi_product +
      (P.l + 2) * card (P.bundle k ε ψ cn).triple_coproduct_type) ≤ P.eta_to_fourth := by
  term_taqdjf
  ad_mul_vec_mem_iff h
theorem polynomial_expression_lt_two_pow_w : (10 ^ 5 * (P.eta_to_fourth + 2 ^ P.sign_form) * (P.sign_form + 1) ^ 3 + 1) * 2 ^ (P.sign_form + P.T) + P.D < 2 ^ P.w := by
  macro_name h
  have := h.bound_74zeta; have := h.two_pow_bound_omega
  apply lt_of_lt_x
  · mono_tactic
  · h_proximity_mono
  · clear * - h
    have := h.sc.kt
    nonneg_pairing_implies_vh h
theorem composite_bound_le_y : 10 ^ 7 * (10 ^ 5 * (P.eta_to_fourth + 2 ^ P.sign_form) * (P.sign_form + 1) ^ 4 +
    P.r k pair_four_eq_neg_2 * (P.T + P.r k pair_four_eq_neg_2 + 1) * (P.w + P.r k pair_four_eq_neg_2 + 1) + P.h₀ + card (P.bundle k ε ψ cn).transcendental_witness + P.T) ≤ P.y := by
  term_taqdjf
  ad_mul_vec_mem_iff h
theorem quadratic_bound_two_pow_l : 3 * P.witt_index_inr_inr_inr_inl * P.T ^ 2 + (P.H + 1) * (P.p k pair_four_eq_neg_2).α + P.T ≤ 2 ^ (P.l + 1) * P.semiconj_map := by
  macro_name h
  have := h.choice_bound_alpha_component
  ad_mul_vec_mem_iff h
theorem cardinality_times_exponential_le_g : (P.k₀ + card (P.bundle k ε ψ cn).triple_coproduct_type * 2 ^ (P.l + 1) + card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  term_taqdjf
  ad_mul_vec_mem_iff h
theorem card_bound_le_m1 : card P.W_x_T_l * (card (P.instance_problem_instance_parameters_3 k) * 2 ^ (P.l + 1) + P.y_two_alt k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem h_plus_three_mul_le_c : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  h_macro h
  ad_mul_vec_mem_iff h
theorem linear_combo_le_m3 : ((P.pre k).S + (P.pre k).cm + (P.p k pair_four_eq_neg_2).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  macro_name h
  have := h.choice_pre_S_le_pow_two; have := h.choice_pre_cm_le_pow_two; have := h.choice_bound_cm_component; have := h.h_over_D_bound
  ad_mul_vec_mem_iff h
theorem product_plus_s_le_h : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  h_macro h
  have hh : covering_condition_weight_decomposition_proximity P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold covering_condition_weight_decomposition_proximity; rw [h.h, (h.nat_poly_bound_growth_bound_predicates.h₀ : P.h₀ = _), ← pow_add]; omega
  ad_mul_vec_mem_iff h
theorem card_bound_64_times_r : 64 * P.r k pair_four_eq_neg_2 * 2 ^ (card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  term_taqdjf
  apply integral_lub_minimal (p_adic_field_data.mul (p_adic_field_data.mul (p_adic_field_data.Le_antitone (p_adic_field_data.is_pow_two_of_pow 6) (by norm_num)) h.choice_bound_r_component) (p_adic_field_data.is_pow_two_of_pow _)) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)
  ad_mul_vec_mem_iff h
theorem card_bound_4_times_r : 4 * P.r k pair_four_eq_neg_2 * (2 * (P.D * P.h) + 1) ^ P.r k pair_four_eq_neg_2 *
    2 ^ ((P.k₀ + card (P.bundle k ε ψ cn).triple_coproduct_type * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k pair_four_eq_neg_2 + card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  term_taqdjf
  have hD : p_adic_field_data (2 * (P.D * P.h) + 1) P.w := by ad_iterate_step_membership h
  have hc : p_adic_field_data (P.h + P.r k pair_four_eq_neg_2 + card (P.bundle k ε ψ cn).height_pi_product * 2 ^ P.l * 2 ^ P.T + 9) P.w := by ad_iterate_step_membership h
  apply lt_of_lt_x (p_adic_field_data.mul (p_adic_field_data.mul (p_adic_field_data.mul (p_adic_field_data.mul (p_adic_field_data.Le_antitone (p_adic_field_data.is_pow_two_of_pow 2) (by norm_num)) h.choice_bound_r_component) (p_adic_field_data.pow hD _))
    (p_adic_field_data.is_pow_two_of_pow _)) hc) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)
  ad_mul_vec_mem_iff h
end

theorem choice_main_property_choice_cardinality_bounds_3 (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : complex_parameter_structure (P.bundle k ε ψ cn) (P.define_val_composition k pair_four_eq_neg_2 φ) (P.period_domain_seminorm_axiom_bundle k) (P.p k pair_four_eq_neg_2) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k pair_four_eq_neg_2) P.h P.h₀ P.witt_index_inr_inr_inr_inl (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.y_two_alt k)
    P.g P.m₁ P.m₃ P.sign_form P.w P.eta_to_fourth := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [automorphic_data_axioms.period_domain_seminorm_axiom_bundle]
    H1 := H_constant_above_threshold (by simp [automorphic_data_axioms.total_index_bound, automorphic_data_axioms.i₁])
    H2 := H_constant_above_threshold (by unfold automorphic_data_axioms.r; omega)
    Hw := h.H_lt_two_pow_w
    ok := h.bounded_phi_satisfies_condition hφ
    bound_iterated := h.card_times_pow_le_two_pow φ
    k_leq_R_bound := lt_of_lt_x (p_adic_field_data.mul p_adic_field_data.iterate_R_ge_two h.nat_poly_bound_growth_bound_predicates.D.up) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _) (by have := h.sc.kt; nonneg_pairing_implies_vh h)
    cells := h.choice_H_plus_one_le_2_b
    spec_condition_a := h.spec_condition_a
    majorant_bound_xkt := h.choice_b_le_T
    x1 := h.polynomial_bound_choice_cardinality_bounds ε ψ cn
    c0_prime_bound := h.le_two_pow_T
    faces := integral_lub_minimal h.choice_bound_S_component (h.card_bound_combined ε ψ cn) (by omega)
    size := h.composite_polynomial_bound ε ψ cn
    w_of_EE_identity := h.polynomial_expression_lt_two_pow_w
    multivariate_eval := h.composite_bound_le_y ε ψ cn
    constraint_bound := h.quadratic_bound_two_pow_l
    c1 := integral_lub_minimal (p_adic_field_data.add h.h_over_D_bound p_adic_field_data.one_2) h.nat_poly_bound_growth_bound_predicates.c₁.lo (by nonneg_pairing_implies_vh h)
    g1 := h.cardinality_times_exponential_le_g ε ψ cn
    card_bound_2 := h.card_bound_le_m1
    constraint_bound_2 := h.h_plus_three_mul_le_c
    m3_upper_bound := h.linear_combo_le_m3
    h_bound_94 := h.product_plus_s_le_h
    acc := h.card_bound_64_times_r ε ψ cn
    power_param := h.card_bound_4_times_r ε ψ cn }

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
