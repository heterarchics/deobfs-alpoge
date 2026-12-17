module
public import Proofs.height_bound_framework
public import Proofs.monomial_degree_bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

private theorem normalized_function_bounds {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : move_type r → ℝ} (ho : 0 ≤ o)
    (h_o_le_h : o ≤ h) (hA : 0 ≤ A) (h_a_le_bound : A ≤ q * h + o) (left_kernel_of_one_minus_eps : 10 * (q + 2) * h ≤ J) (j_squared_eq_neg_one : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (cubic_diophantine_bound_for_helper_fn : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ move_type.reduce_a_x ≤ h + o) (hb : ℓ move_type.reduce_b_x ≤ h + o)
    (hβ : ℓ move_type.beta ≤ (q * h - A + o) / r) (hc : ℓ move_type.exists_n_eval_nonzero ≤ A + o) (x : move_type r) :
    ℓ x ≤ piecewise_weight_function q r h o A J (fun y => ℓ y / J) x * J ∧ piecewise_weight_function q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ piecewise_weight_function q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans h_o_le_h
  have h_choose_q : 0 ≤ q * h := mul_nonneg hq hh
  unfold piecewise_weight_function
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ j_squared_eq_neg_one]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') j_squared_eq_neg_one.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
      exact hc
    · rw [div_le_iff₀ j_squared_eq_neg_one]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne'], ?_, div_nonneg (hℓ x) j_squared_eq_neg_one.le⟩
    rw [div_le_iff₀ j_squared_eq_neg_one]
    linarith [cubic_diophantine_bound_for_helper_fn x]

theorem theorem_implication_chain_asserted : theorem_implication_chain_height_bound_framework_4 := by
  intro bound_result_2 h_intro_var_20 h_finite_dim_field h_nm main_result_ref h_extra_24 h_extra_59 h_one_le_max cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ h_exists_f G hG hsq B hB a b
    hb hy h_poly_coeff_nonneg
  by_contra hcon
  obtain ⟨hgk, -, hgk_component, -, -, total_coeff_degree, norm_inv_two_real_le_one, hl, -⟩ := h_finite_dim_field s m κ d q t hd hq
  have hB0 : 0 ≤ B := (height_nonneg_height_bounds_and_polynomial_evaluation _).trans (hB 0)
  have hL := discriminant_log_bound_at_least_one_height_bound_monomial_system F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ composite_bound_height_bound_framework_4 s m κ d q t := by exact_mod_cast hgk_component
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (q_t_bound q t) * (discr_log_bound_height_bound_monomial_system F + B) := ⟨_, rfl⟩
  have h_o_nonneg : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ bound_q_s_l_m q s (s_q_t_bound s q t) m * o := mul_nonneg (Nat.cast_nonneg _) h_o_nonneg
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) h_o_nonneg
  have moller_character_formula : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) h_o_nonneg
  have h_log_height_bound_3 : (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      diophantine_approximation_height_bounds.ht ((a : F) / b) := by
    have e : (param_M_m_formula cF s m d q t J₀ Q : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) =
        (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (discr_log_bound_height_bound_monomial_system F + B) := by
      rw [ho, param_M_m_formula]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ discr_log_bound_height_bound_monomial_system F + B)
    linarith
  have lattice_eq : (Q : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) := by
    have e : (param_M_m_formula cF s m d q t J₀ Q : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) =
        (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (discr_log_bound_height_bound_monomial_system F + B) := by
      rw [ho, param_M_m_formula]
      push_cast
      ring
    have h1 : (Q : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ Q * (discr_log_bound_height_bound_monomial_system F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (discr_log_bound_height_bound_monomial_system F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) h_o_nonneg
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (q_t_bound q t) (bound_q_m q m) h_exists_f hq norm_inv_two_real_le_one G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_o_le_h := fd.small.2
  have norm_le_one_2 : 1 ≤ h := by linarith
  have h_scaled_height : (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have z_sub_x_ne_zero : 8 * d * o ≤ h := by linarith
  have ideal_le_lies_over : Q * (2 * o) ≤ h := by linarith
  have hN : height_sum_def q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (bound_q_m q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have j_le_exp_t : scaling_factor_expression d q m h = 10 * d * P * h := by rw [hP, scaling_factor_expression]
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ bound_q_m q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have h_nonvanishing_13 : 0 ≤ P * h := mul_nonneg (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
  have hdP : 10 * P * h ≤ scaling_factor_expression d q m h := by
    rw [j_le_exp_t]
    linarith [mul_nonneg (sub_nonneg.2 hd') h_nonvanishing_13]
  have h_is_unit_diff : 6 * d * h ≤ scaling_factor_expression d q m h := by
    rw [j_le_exp_t]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have j_squared_eq_neg_one : 0 < scaling_factor_expression d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have cubic_diophantine_bound_for_helper_fn : ∀ x, log_house (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have house_bound_by_sup_embeddings : ∀ x, negation_vector (Algebra.norm ℤ (z x)) ≤ d * log_house (z x) := fun x => by
    have := norm_le_finrank_mul_height (z x)
    rwa [h_exists_f] at this
  have h_extra_54 : 10 * ((q : ℝ) + 2) * h ≤ scaling_factor_expression d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 height_bound_with_discriminant_height_and_lattice_definitions]
  have hwt := normalized_function_bounds (q := q) (J := scaling_factor_expression d q m h) (ℓ := fun x => log_house (z x)) (by omega) h_o_nonneg h_o_le_h
    fd.mean.1 fd.mean.2 h_extra_54 j_squared_eq_neg_one (fun x => height_nonneg_height_bounds_and_polynomial_evaluation _) (fun x => by linarith [cubic_diophantine_bound_for_helper_fn x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have diff_at_smul : h ≤ d * h := le_mul_of_one_le_left height_bound_with_discriminant_height_and_lattice_definitions hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : move_type (q_t_bound q t) → ℝ, τ = piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h)
      (fun y => log_house (z y) / scaling_factor_expression d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have h_eps_prop : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * scaling_factor_expression d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have negation_vector_bound_5 : ∀ x, negation_vector (Algebra.norm ℤ (z x)) ≤ scaling_factor_expression d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (cubic_diophantine_bound_for_helper_fn x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := house_bound_by_sup_embeddings x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) h_nonvanishing_13
    rw [j_le_exp_t]
    linarith
  have hrel : ∀ i, (constraint_vector (𝓞 F) (q_t_bound q t) (bound_q_m q m) G' s₀ n₀ M i).totalDegree ≤
        composite_bound_height_bound_framework_4 s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((constraint_vector (𝓞 F) (q_t_bound q t) (bound_q_m q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          scaling_factor_expression d q m h) ∧
      eval z (constraint_vector (𝓞 F) (q_t_bound q t) (bound_q_m q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(h_nm (𝓞 F) q (q_t_bound q t) (bound_q_m q m) G' s₀ n₀ M norm_inv_two_real_le_one fd.double_variable_polynomial_map i).trans total_coeff_degree, fun c => by
      have h1 := main_result_ref F (q_t_bound q t) (bound_q_m q m) G' s₀ n₀ M o norm_inv_two_real_le_one h_o_nonneg fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * log_house _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ j ≤ composite_bound_height_bound_framework_4 s m κ d q t ∧
      negation_vector (Algebra.norm ℤ (z (var_selector (q_t_bound q t) j))) ≤ scaling_factor_expression d q m h / 5 ∧
      0 ≤ weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ τ j ∧
      weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ τ j + 1 / (composite_bound_height_bound_framework_4 s m κ d q t : ℝ) ≤
        power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ j *
          (negation_vector (Algebra.norm ℤ (z (var_selector (q_t_bound q t) j))) / scaling_factor_expression d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), negation_vector_bound_5 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨g_at_base, g1⟩ := bound_result_2 d q t s m κ h o A (height_sum_def q G a b) (fun y => log_house (z y) / scaling_factor_expression d q m h)
        hd hq (by linarith) h_o_nonneg h_scaled_height fd.mean.1 fd.mean.2 hN
      rw [← hτ] at g_at_base g1
      exact ⟨g_at_base, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead j_squared_eq_neg_one.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨g_at_base, g1⟩ := h_intro_var_20 d q t s m κ h o A (fun y => log_house (z y) / scaling_factor_expression d q m h) hd hq (by linarith) h_o_nonneg z_sub_x_ne_zero
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at g_at_base g1
      exact ⟨g_at_base, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a j_squared_eq_neg_one.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, norm_nonneg_z⟩ := fd.ne
  have combined_geometry_hyp : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z move_type.reduce_a_x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 norm_nonneg_z)
  have neg_vec_bound_4 : negation_vector (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z move_type.reduce_a_x)) ≤
      composite_bound_height_bound_framework_4 s m κ d q t * scaling_factor_expression d q m h := by
    have e1 := p_adic_mul_le_add (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z move_type.reduce_a_x))
    have e2 := p_adic_mul_le_add (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have eval_rename_sum_inr_eq_aeval_map := p_adic_mul_le_add (s₀ * n₀) M
    have bounded_rational_projection_from_linear_map := p_adic_mul_le_add s₀ n₀
    obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := fd.const
    have discriminant_eq : (1 : ℝ) ≤ q_t_bound q t := by exact_mod_cast (by omega : 1 ≤ q_t_bound q t)
    have h_card_bound_15 : negation_vector s₀ ≤ q_t_bound q t * negation_vector s₀ := le_mul_of_one_le_left (valuation_nonneg_witt_vector_weight_filtration _) discriminant_eq
    have delta_prime : negation_vector (Algebra.norm ℤ Δ) ≤ d * log_house Δ := by
      have := norm_le_finrank_mul_height Δ
      rwa [h_exists_f] at this
    have h_d_log_le : d * log_house Δ ≤ d * o := mul_le_mul_of_nonneg_left four_element_fin_vector (by linarith)
    have shifted_cl_index : d * log_house (z move_type.reduce_a_x) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have le_mul_of_one : d * o ≤ d * h := mul_le_mul_of_nonneg_left h_o_le_h (by linarith)
    have h_inv_k_le_h_j : scaling_factor_expression d q m h ≤ composite_bound_height_bound_framework_4 s m κ d q t * scaling_factor_expression d q m h :=
      le_mul_of_one_le_left j_squared_eq_neg_one.le (by linarith)
    linarith [house_bound_by_sup_embeddings move_type.reduce_a_x]
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hσ, h_forall_b_y⟩ := hO F h_exists_f (scaling_factor_expression d q m h) z
    (constraint_vector (𝓞 F) (q_t_bound q t) (bound_q_m q m) G' s₀ n₀ M) (var_selector (q_t_bound q t))
    (power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ) τ (weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ _; linarith) h_eps_prop hrel hst combined_geometry_hyp neg_vec_bound_4
  obtain ⟨h_delta_3, u, w, h_delta_bound, h_bezout⟩ := fd.abbrev_polynomial_in_X
  obtain ⟨poly_coefficient_norm, group_convolution_form, hconst⟩ := h_extra_59 hR F p d q σ hσ G' s₀ n₀ M Δ h_delta_3 u w (by omega) fd.double_variable_polynomial_map h_delta_bound h_bezout
    (fun hdvd => h_mem_filter_snd (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (s_q_t_bound s q t) m κ d (q_t_bound q t) (composite_bound_height_bound_framework_4 s m κ d q t) hc hd hq norm_inv_two_real_le_one hl le_rfl p
    hkp poly_coefficient_norm τ (fun x => (hwt x).2.2)
  have algebra_map_injective_2 := h_extra_24 F p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d q (q_t_bound q t) m (bound_q_m q m) σ G' s₀ n₀ M poly_coefficient_norm group_convolution_form hconst
  rw [null_submodule_with_weights, ← algebra_map_injective_2] at he
  exact h_one_le_max F p d (q_t_bound q t) m σ z e hσ (fun hdvd => h_mem_filter_snd (hdvd.mul_left _)) (h_forall_b_y _ he)

end bounded_height_framework.height_bound_framework
