module
public import Proofs.flat_tower_height

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open bounded_approximation_arrays

theorem contradiction_from_hypotheses_circuit_complexity_encoding_3 (h₁ : dyadic_decomposition_complexity_conjecture) (h₂ : spanning_set_decomposition_conjecture) : False := by
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := threshold_time h₁ h₂
  obtain ⟨cp, h_submodule_pow_le⟩ := main_existence_theorem_circuit_complexity_encoding_7
  obtain ⟨e', coroot_commutes_with_other_e, hP⟩ := existence_of_large_exponent_witness ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, h_comb_bound, hxC, hW⟩ := special_vector_sum_or_zero e'
  have z_sub_x_ne_zero : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) coroot_commutes_with_other_e).trans hcx
  obtain ⟨C', hT⟩ := perturbed_point hc z_sub_x_ne_zero h_comb_bound hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := existence_of_secondary_bound (hc.trans ((Nat.le_self_pow (by norm_num) c).trans z_sub_x_ne_zero)) hT
  obtain ⟨C₃, hY⟩ := uniform_entry_bound (by omega) hc hcx h_comb_bound hxC hc₂ hW hT
  obtain ⟨evaluation_norm_bound, β, rho_lift_mul, h_rho_cond_2, hq⟩ := existence_of_approximation_circuit_complexity_encoding_3 h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, evaluation_norm_bound, β, rho_lift_mul⟩ rfl h_rho_cond_2
  set k : natural_params_struct := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.c0_prime_bound h.n0_times_c0_cubed_bound
  obtain ⟨ε⟩ := nonempty_additive_equiv_sum P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := h_submodule_pow_le P.T (P.H + 1) P.π P.q P.b P.cubic_rational_function_identity h.l1 (Nat.succ_pos _) h.choice_H_plus_one_le_2_b h.choice_b_le_T h.choice_q_H_pi_bound
    (le_trans (by omega) h.m_divisible_by_three) h.choice_cp_log_q_bound h.le_H_plus_one_times_pi
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.triangular_group_structure × Bool ⊕ Fin P.semiconj_map ↪ bool_vec P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.m_divisible_by_three)
  have h0 : card (@Val.full_partition_conditions Val.multiplicative_map_preserves_nilpotent) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@circuit_element Val.multiplicative_map_preserves_nilpotent) = 6561 := by rw [@card_formula_circuit_complexity_encoding_3 Val.multiplicative_map_preserves_nilpotent, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, h_transpose_commute, hS⟩ := L Val.multiplicative_map_preserves_nilpotent P.D₁ 1 (P.l + 1) P.I₁ P.Co P.theta_span_condition_cyclotomic_field_height_bounds P.no
    (k.a * P.I₁ + 1) P.γ₁ P.p_adic_field_data_2 nofun h.one_le_I_one h.one_le_two_pow_nat h.positive_definite_preserved_by h.k_times_Co_le h.n0_mul_pow_three_le_no h.no_divides_two_pow_l_plus_one h.K_mul_no_le_two_pow h.K_Co_no_mul_le_D_one h.one_le_gamma_one h.gamma_one_le_two_pow_I_one le_rfl
    (by rw [hfac]; exact h.six561_plus_k_a_I_one_lt_two_pow)
  have hPl : card (P.bundle k ε ψ cn).transcendental_witness = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) := by simp
  refine main_contradiction_theorem (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.bound_C0_C0prime_beta_times_n_le_D)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(discrepancy_monotone_in_D h.zero_pos_def h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => tensor_step_sup h L hX hY h_rho_cond_2 hφ v1 v2 (by simpa [h0] using v3)
      (h_transpose_commute P.q₁ h.two_pow_k_a_I_one_mul_gamma_one_le_two_pow_l_plus_one (by rw [hfac]; exact h.six561_plus_k_a_I_one_plus_le_q_one) h.k_a_plus_1000_le_q_one h.l_plus_one_le_q_one) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have exists_integer_valued_element_sharing_kernel := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.bundle k ε ψ cn).transcendental_witness ⟨P.period_domain_seminorm_axiom_bundle k, P.eq_pow_two_4, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.W_x_T_l))) h.one_le_y_x
      (hPl ▸ h.two_pow_l_plus_one_mul_expression_le_y) rfl h.nine_mul_y_mul_two_pow_k_a_I_one_le_two_pow_T_prime h.two_pow_k_a_I_one_mul_sigma_one_le_n_one h.D1 rfl (flat_at_level_one h) h.c_one_plus_product_term_plus_s_le h.opaque_predicate_on_partition_parameters (by rw [hPl]; exact h.two_mul_sum_le_two_pow_T_times_card_times_product)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact main_existence_with_good_set exists_integer_valued_element_sharing_kernel le_rfl (by simp) h.bound_iterated h.k_leq_R_bound (Nat.two_pow_pos _) h.card_le_two_pow_T h.choice_H_plus_one_le_2_b h.spec_condition_a h.choice_b_le_T h.block_matrix_assembly h.le_two_pow_T

end
end entropy_decomposition_determinant.circuit_complexity_encoding
