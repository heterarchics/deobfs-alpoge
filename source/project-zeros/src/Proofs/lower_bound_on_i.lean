module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.main_lower_bound

theorem main_lower_bound_on_I {k σ' Y field_bound_b_exponential full_theorem_hypotheses_bundle NF o ε T M Θ c Pl hw degree_bound_structure Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_o_nonneg : 0 ≤ o) (h_eq_image : o ≤ 1) (o_le_inv_t : o * T ^ 10 ≤ ε)
    (log_height_nonneg : 0 ≤ Y) (h_norm_bound_63 : Y ≤ field_bound_b_exponential) (h_field_bound_3 : field_bound_b_exponential ≤ T) (h_log_height_nonneg_4 : 0 ≤ full_theorem_hypotheses_bundle) (h_norm_le_t : full_theorem_hypotheses_bundle ≤ T) {w_val_5 : ℝ} (h_nonneg_9 : 0 ≤ w_val_5) (block_action_eq : w_val_5 ≤ full_theorem_hypotheses_bundle)
    (p_j_eq_two_false : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (field_bound_exp : field_bound_b_exponential ≤ 2 * M * Θ) (h_apply_5 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (h_nf_nonneg : 0 ≤ NF) (hNF : NF ≤ k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_e0_pos : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * degree_bound_structure - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * field_bound_b_exponential + o * (k * (σ' * (w_val_5 + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * degree_bound_structure - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have transition_matrix_existence : 0 ≤ k := by linarith
  have h_sigma_exists : 0 ≤ σ' := by linarith
  have b_exp_nonneg : 0 ≤ field_bound_b_exponential := log_height_nonneg.trans h_norm_bound_63
  have h_card_bound_25 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have h_det_norm_lower_bound : 2 * Pl + 14 * (k * field_bound_b_exponential) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases p_j_eq_two_false with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_apply_5
      have hY : field_bound_b_exponential = 0 := le_antisymm (by simpa using field_bound_exp) b_exp_nonneg
      subst hP hY
      simp
    · have omega1_relation : 0 ≤ M := by linarith
      have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
      have mf_height_exponent_bound : Θ ≤ Θ ^ 2 := by nlinarith
      have h_card_bound_59 : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right omega1_relation (by nlinarith)
      have h1 : field_bound_b_exponential ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left mf_height_exponent_bound omega1_relation
        linarith
      have h2 : k * field_bound_b_exponential ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 transition_matrix_existence
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have reduction_coordinate_height_dichotomy : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have h_k_prop : 0 ≤ k * σ' * o := by positivity
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have t_plus_s1_ne : 40 * T ≤ T ^ 10 := by
    have h_sub_ne_zero : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ analytic_approx (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * field_bound_b_exponential ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left h_field_bound_3 (by positivity)
  have pfaffian_as_determinant_of_submatrix : o * (k * (σ' * (w_val_5 + o))) ≤ k * σ' * o * (T + 1) := by
    have : w_val_5 + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this h_k_prop
    have e : o * (k * (σ' * (w_val_5 + o))) = k * σ' * o * (w_val_5 + o) := by ring
    rw [e]; exact h
  have h_unit_valuation : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (h_norm_bound_63.trans h_field_bound_3) log_height_nonneg h_o_nonneg
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right h_card_bound_25 (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have nf_plus_y_bound : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * full_theorem_hypotheses_bundle) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left h_norm_le_t (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * full_theorem_hypotheses_bundle) = k * σ' * full_theorem_hypotheses_bundle := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left h_eq_image (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right transition_matrix_existence hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_card_bound_25
      linarith [h_norm_bound_63.trans h_field_bound_3]
    have e1 : k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) = k * (σ' * full_theorem_hypotheses_bundle) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have h_matroid_closure_2 : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul nf_plus_y_bound he₀ h_e0_pos (by positivity)
    linarith
  have h_degree_triple_prop : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_e0_pos he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left h_o_nonneg h_card_bound_25
    linarith
  have h_j_bound_2 : 5 * (k * σ' * o) * field_bound_b_exponential + o * (k * (σ' * (w_val_5 + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) t_plus_s1_ne
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 h_k_prop
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left o_le_inv_t (by positivity)
      linarith [this]
    have k_sigma_o_t_nonneg : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have reindexed_eq : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * field_bound_b_exponential + 10 * (k * field_bound_b_exponential) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * field_bound_b_exponential :=
      mul_le_mul_of_nonneg_left h_norm_bound_63 (by positivity)
    have e : k * (3 * (σ' * o) + 10) * field_bound_b_exponential = 3 * (k * σ' * o) * field_bound_b_exponential + 10 * (k * field_bound_b_exponential) := by ring
    linarith
  have exp_nilpotent_intertiner : k * ((σ' * o + 4) + σ' * o) * field_bound_b_exponential = 2 * (k * σ' * o) * field_bound_b_exponential + 4 * (k * field_bound_b_exponential) := by ring
  linarith

end spectral_character_approximation.global_zeta_properties.main_lower_bound
