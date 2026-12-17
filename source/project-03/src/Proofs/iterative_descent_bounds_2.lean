module

public import Proofs.iterative_descent_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

variable {V : Val} {dual_pair_separation : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def atom_2 (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def iterate_bound_arithmetic (V : Val) (dual_pair_separation : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ atom_2 W k → D * atom_2 W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ atom_2 W k ≤ atom_2 W' (k / μ) ∧ 2 * atom_2 W' (k / μ) ≤ A * atom_2 W k ∧
      ∀ p : box_parameter, i + (p.case_2 + E) ≤ i₁ → box_bound_combined dual_pair_separation T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        box_bound_combined dual_pair_separation T h i (p + make_tuple K E (D * atom_2 W k)) W (2 ^ (2 * k)) (b * k)

lemma exists_bound_pair {γ L k k' : ℕ} (h_gamma_nonneg : 0 < γ) (h_zero_smul : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le h_gamma_nonneg, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) h_gamma_nonneg
  have e_base_sequence : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, e_base_sequence, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def nu_bound_definition (C μ : ℕ) : ℕ := 2 * μ * shifted_cl_index C + 1

lemma def_nu_bounds {μ X k k' : ℕ} (mu_is_nonzero : 0 < μ) (drop_first_var_aeval : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * shifted_cl_index C + 2) * μ ≤ X) : shifted_cl_index C * k + 1 ≤ nu_bound_definition C μ * k' ∧ nu_bound_definition C μ * k' + shifted_cl_index C * k + 1 ≤ X * k' ∧
      nu_bound_definition C μ * (k' + 1) ≤ 2 * (2 * shifted_cl_index C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (shifted_cl_index C) h2
  have a2 := Nat.mul_le_mul_left (shifted_cl_index C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have a_le_t_minus_invR_times_J_with_Q : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ mu_is_nonzero
  have ackermann_bound_by_A : nu_bound_definition C μ * (k' + 1) ≤ nu_bound_definition C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [nu_bound_definition] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma step_three (H : inductive_step_propagation x c c₂ C) (H' : section_data x C C') (E : flatness_bound_condition V dual_pair_separation x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (embed_real_to_complex_complex_exponential_fundamentals : c ≤ x)
    (xC : x ≤ C) (c_lower_bound : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (poly_f : 0 < r) (mu_is_nonzero : 0 < μ)
    (hX : (4 * shifted_cl_index C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : log_cubed_bound (x ^ l * w₀ * (x ^ r * (shifted_cl_index C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (h_kappa_ge_one : n ≤ κ)
    (h_softplus_cont_diff : r * C + 1 ≤ κ) (h_nu_bound : nu_bound_definition C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    iterate_bound_arithmetic V dual_pair_separation T h i₀ i₁ K (shifted_cl_index C) μ (3 * r) (32 * (2 * shifted_cl_index C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * nu_bound_definition C μ * x ^ r * shifted_cl_index C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_length_bound_4 hW boolean_component_weight hD
  have equivariant_pair_congruence : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans embed_real_to_complex_complex_exponential_fundamentals
  have h_lambda_2 : 1 ≤ Λ := (gl_lift_to_subring_positive _).trans hΛ
  have h_coeff_ge : 60 ≤ shifted_cl_index C := Nat.le_add_left _ _
  have h_kappa_le_div : κ ≤ k / μ := (Nat.le_div_iff_mul_le mu_is_nonzero).2 (by omega)
  have ceiling_quotient_formula := Nat.mul_div_le k μ
  have action_intertwines_real := Nat.lt_mul_div_succ k mu_is_nonzero
  generalize k / μ = k' at *
  have drop_first_var_aeval : 0 < k' := by omega
  have degree_formula_local_embedding_approximation : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ drop_first_var_aeval]
  have unit_shift_lemma : k' ≤ k := (Nat.le_mul_of_pos_left _ mu_is_nonzero).trans ceiling_quotient_formula
  obtain ⟨l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := def_nu_bounds mu_is_nonzero drop_first_var_aeval ceiling_quotient_formula degree_formula_local_embedding_approximation hX
  obtain ⟨w, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, h_val_eq_max⟩ := w_divisibility_existence (C := C) (r := r) E.2.2.2.1 (h_kappa_ge_one.trans h_kappa_le_div) (h_softplus_cont_diff.trans h_kappa_le_div)
  have h_zero_smul : 0 < nu_bound_definition C μ := Nat.succ_pos _
  generalize nu_bound_definition C μ = L at *
  have h_w_pos_3 : 0 < w₀ := by omega
  have t_le_x_pow_w : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ h_nu_bound t_le_x_pow_w
  have h_beta_3 : 0 < β := by omega
  obtain ⟨B, G, e_base_sequence, quaternion_complex_linear_matrix, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := exists_bound_pair (by positivity) h_zero_smul
    (h_nu_bound.trans (Nat.pow_le_pow_right two_pos h_kappa_le_div)) unit_shift_lemma
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * shifted_cl_index C * atom_2 W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (atom_2 W k), ← hR] at hD ⊢
  have extended_weight_root_height_bounds_3 : w ≤ shifted_cl_index C * k := le_trans (by omega) (Nat.mul_le_mul_left _ unit_shift_lemma)
  have exponential_size_bound : L * k' + shifted_cl_index C * k + 1 ≤ b := q_times_H1_times_exp_le_H1_pi.trans (hb ▸ Nat.mul_le_mul_left _ torsion_setup_w_four_eq_zero)
  have product_le_exponential : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have card_le_two_pow_threshold : b ≤ x ^ r * (shifted_cl_index C * T) := by rw [hb]; gcongr; exact extended_weight_root_height_bounds_3.trans (by gcongr)
  have complex_expression_le_bound : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k h_coeff_ge; omega
  have cp_log_q_times_H1_pi_le_q_times : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_coeff_ge; omega
  have local_term_lattice_bound : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (shifted_cl_index C * (k + 1))) := by
          rw [hb]; gcongr; exact extended_weight_root_height_bounds_3.trans (by gcongr; omega)
      _ = R := by rw [hR, atom_2]; ring
  have galois_root_adjoin : atom_2 W k ≤ W * L * (2 * g) * w :=
    calc atom_2 W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact cp_log_q_times_H1_pi_le_q_times.trans (Nat.mul_le_mul_left _ torsion_setup_w_four_eq_zero)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← eta2_over_eta3_cubed]; ring
  have integral_element_valuation_characterization : c ^ r * (W * L * G) * 2 ^ (2 * k') * (shifted_cl_index C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (shifted_cl_index C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, atom_2]; ring
  have h_r_le_lambda_r : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h_lambda_2
  have inductive_step_propagation : W ≤ W * L := Nat.le_mul_of_pos_right _ h_zero_smul
  have w_le_wlg : W ≤ W * L * G := inductive_step_propagation.trans (Nat.le_mul_of_pos_right _ quaternion_complex_linear_matrix)
  refine ⟨c ^ r * (W * L * G), w_le_wlg.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp bounded_monomial_support => ?_⟩
  · calc atom_2 W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [atom_2]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact cp_log_q_times_H1_pi_le_q_times.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [atom_2, e0]; ring
  · calc 2 * atom_2 (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [atom_2, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * shifted_cl_index C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [atom_2]; ring
  have scaled_product_param : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have eval_rename_sum_inr_eq_aeval_map : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have bounded_rational_projection_from_linear_map : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have auxiliary_lie_divisor_coefficient_bound : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ h_beta_3
  have main_hypotheses_implication_lie_lattice_entry_bounds : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have secondary_hypotheses_implication : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (bounded_rational_projection_from_linear_map ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (boolean_component_weight.trans galois_root_adjoin)
  have index_three : 0 < b := by omega
  have h_good_structure : log_cubed_bound (β * b) ≤ Λ := (rank_mono_2 (Nat.mul_le_mul_left _ card_le_two_pow_threshold)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have iterated_tower_bounds : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have approximation_hypotheses_valuation_definitions : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have term_index_type := descent_step_with_explicit_bounds H E c1 embed_real_to_complex_complex_exponential_fundamentals xC c_lower_bound (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 h_val_eq_max hi
    (by omega) (bounded_rational_projection_from_linear_map ▸ g2) (hW₁.trans (hW.trans w_le_wlg)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact local_term_lattice_bound)
    integral_element_valuation_characterization (by omega)
    (hb ▸ (rank_mono_2 (Nat.le_mul_of_pos_left _ h_beta_3)).trans h_good_structure) bounded_monomial_support
  have nested_bool_fin_sum_type := descent_with_log_parameter H' E (i := i + (p.case_2 + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ index_three)) (hW₂.trans (hW.trans inductive_step_propagation))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ product_le_exponential))) (e2 ▸ local_term_lattice_bound) (by omega) (eval_rename_sum_inr_eq_aeval_map ▸ h_good_structure)
  rw [eval_rename_sum_inr_eq_aeval_map] at nested_bool_fin_sum_type
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at term_index_type
  have adjoint_nilpotent_bilinear := compose_predicates (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) h_beta_3 e_base_sequence
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 exponential_size_bound (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) term_index_type nested_bool_fin_sum_type (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega))
  refine box_bound_combined.mono adjoint_nilpotent_bilinear ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega)) le_rfl le_rfl le_rfl
  have rational_function_construction_period_pair_lattice_structure : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_tuple, scaled_product_param, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end iterative_descent_bounds
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
