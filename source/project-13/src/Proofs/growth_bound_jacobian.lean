import Proofs.polynomial_height_bounds_2
import Proofs.ideal_transfer_approximation
import Proofs.diophantine_growth_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open Fintype (card)

private theorem g_lower_bound_linear {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem g_lower_bound_cubic {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem truncated_lemma {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := g_lower_bound_linear hS.1 y
  have fiber_product_construction : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (g_lower_bound_linear hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (g_lower_bound_cubic hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le fiber_product_construction 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem pointwise_domination {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') (y : ℕ) : G y ≤ G' y := by
  have h := truncated_lemma hS y
  nlinarith

private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have k_at_least_three : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have eval_rename_sum_inr_eq_aeval_map : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have bounded_rational_projection_from_linear_map : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [bounded_rational_projection_from_linear_map, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem power_bound_with_growth_functions {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (polynomial_power_inequality_witt_vector_valuation_filtration_3 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (truncated_lemma hS y)))

private theorem mean_log_abs_norm_zero (F : Type) [Field F] [NumberField F] : normalized_norm (0 : 𝓞 F) = 0 := by
  simp [normalized_norm, bounded_height_framework.negation_vector]

theorem base_to_prime_implication_holds : step_base_to_main := by
  intro h_closed_bound a G G' hS h_nondeg_jacobian_lift ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_y_def_5
  set b := y + k with b_def_2
  set c := 4 * k with h_c_def
  have hc : 0 < c := by omega
  have diophantine_approximation_property_holds_integral_extension_auto : k ≤ b := by omega
  have h_log_le_sub_one : k ≤ c * b := diophantine_approximation_property_holds_integral_extension_auto.trans (Nat.le_mul_of_pos_left b hc)
  have y_hyp : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := power_bound_with_growth_functions hS hk
  set Q : ℕ := (c * b + 2) ^ G y with def_q
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M group_action_jet_smoothness hz hr hg hM h_main
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, analyticity_hyp⟩ := h_closed_bound F
  have complexification_tensor_lift : 1 ≤ height_bound_function_number_field_height_approximation (G y) F := (analyticity_hyp (G y)).1
  have hmono : height_bound_function_number_field_height_approximation (G y) F ≤ height_bound_function_number_field_height_approximation (G' y) F := (analyticity_hyp (G y)).2.2 _ (pointwise_domination hS y)
  have h_mul_le_succ := scale _ group_action_jet_smoothness
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_c_def]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_period_domain_exists : J ≤ c * J := by nlinarith
  have h_dim_bound : (k : ℝ) ≤ b := by exact_mod_cast diophantine_approximation_property_holds_integral_extension_auto
  have k_div_r_nonneg : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_height_error_eq : ((c * b + 2 : ℕ) : ℝ) ^ G y * height_bound_function_number_field_height_approximation (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [def_q]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_nondeg_jacobian_lift F ι κ n s y (c * b) (c * J) le_rfl y_hyp hn (by exact_mod_cast h_height_error_eq)
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, h_ideal_membership_2⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_log_le_sub_one, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ log_house ((r i).coeff a) := bounded_height_framework.height_bound_monomial_system.nonneg_height_bound_monomial_system_2 _
      have h2 : (Q : ℝ) * log_house ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_period_domain_exists)
    (fun j hj => by
      obtain ⟨hg1, h_diag_bound, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_log_le_sub_one, fun h0 => ?_, div_nonneg h_diag_bound hcpos.le, ?_⟩
      · rw [h0, mean_log_abs_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (normalized_norm (z (u j)) / (c * J)) =
            (g j * (normalized_norm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [k_div_r_nonneg]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_dim_bound hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [k_div_r_nonneg]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_period_domain_exists j_squared_eq_neg_one.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_mem_filter_snd, lt_of_le_of_lt h_log_le_sub_one hkp, fun P hP =>
    h_ideal_membership_2 P (bounded_height_framework.height_bound_implications.Core.null_set_monotonicity p _ n h_log_le_sub_one hcpos _ _ γ _ s hP)⟩

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
  bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_3 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open Fintype (card)

namespace step_rational_variant

theorem fourth_power_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem lower_bound_linear_growth {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := fourth_power_lower_bound hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem quadratic_le_fourth_power {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end step_rational_variant

open step_rational_variant bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.witt_vector_monotonicity in
theorem rational_bound_variant_holds : step_rational_variant := by
  intro hL a G G' reduce_polynomial_identity_to_S main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := reduce_polynomial_identity_to_S.1
  have hmono := hG.1
  have total_coeff_degree : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_deriv_degree_le : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_forall_b_y⟩ := main_nonvanishing_estimate n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', desc_factor, hk'⟩ := h_forall_b_y k κ A
  set log2_color_count : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ log2_color_count := by omega
  obtain ⟨ρ, hρ, log_bound⟩ := seq_elem γ α β σ den num e u n (max k k') A A κ E log2_color_count Q r hσ hn hsize
    (height_le_mono hden (by omega)) (fun l => height_le_mono (hnum l) (by omega)) hr
  have h1 := lower_bound_linear_growth hG g
  have h2 := lower_bound_linear_growth hG (G g)
  have h3 := lower_bound_linear_growth hG (G (G g))
  have h4 := lower_bound_linear_growth hG (G (G (G g)))
  have h5 := lower_bound_linear_growth hG (G (G (G (G g))))
  have reduction_coordinate_height_dichotomy := lower_bound_linear_growth hG (G (G (G (G (G g)))))
  have h7 := lower_bound_linear_growth hG (G (G (G (G (G (G g))))))
  have z_sub_x_ne_zero := lower_bound_linear_growth hG (G (G (G (G (G (G (G g)))))))
  have h_sub_ne_zero := lower_bound_linear_growth hG (G (G (G (G (G (G (G (G g))))))))
  have height_of_pair_u_one : t ≤ G (G g) := ht.trans (hmono (by omega))
  have coeff_map_2 : A ≤ G (G (G g)) := (quadratic_le_fourth_power (by omega) height_of_pair_u_one).trans (fourth_power_lower_bound hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have w_iterated_growth : E + k' ≤ G (G (G (G (G g)))) := desc_factor.trans (hmono hsum)
  have h_iterated_bound : log2_color_count ≤ G (G (G (G (G (G g))))) := by omega
  have h_derivation_bounds : G log2_color_count ≤ G' g := by
    refine (hmono h_iterated_bound).trans (le_trans ?_ (reduce_polynomial_identity_to_S.2 g))
    have bilinear_vanishing_main_implication : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [bilinear_vanishing_main_implication]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G log2_color_count := by positivity
  have h_delta_bound_2 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) h_derivation_bounds) h_delta_bound_2.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm weighted_monomial_function
  have left_kernel_of_one_minus_eps : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.lift_scale_factor)) h_delta_bound_2.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (height_bound_monomial_system.nonneg_height_bound_monomial_system_2 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine log_bound F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main.lift_preservation_proposition.diophantine_approximation_monotonicity hL hP (le_max_left _ _) h_derivation_bounds left_kernel_of_one_minus_eps.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_mem_filter_snd den_le_n
    exact witt_condition_monotone_in_k_witt_vector_monotonicity (hk' p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (total_coeff_degree _ _)
          (fun l => h_deriv_degree_le l _ _) den_le_n hτ
      (weighted_monomial_function p s (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd)) (le_max_right _ _)

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer independent_pair_structure non_indep_bounded_is_small unit_criterion_prop)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_growth_bound_algebraic_independence_bounding)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.ideal_scaling_transfer (height_bound_formula_height_bounds_evaluation height_le_mono upward_closed_field_jacobian_criterion_main_3 poly_ratio_height_bound)
open Fintype (card)

private theorem quadratic_plus_two_le_fourth_power {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem quadratic_le_eight_times_square (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem nat_le_exponential {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem exponential_min_lower_bound {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_one_le_rho : 1 ≤ P ^ E * ρ') (h_g_delta_bound : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_one_le_prod : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have wronskian_vanishing_membership : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (nat_le_exponential hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have valuation_subring_integral_2 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ valuation_subring_integral_2, mul_min_of_nonneg _ _ valuation_subring_integral_2, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right wronskian_vanishing_membership h_rho_prime_pos.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_one_le_rho (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right wronskian_vanishing_membership hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_one_le_prod (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_g_delta_bound hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem theorem_implication_chain_holds : theorem_implication_chain_field_jacobian_criterion_main := by
  intro levels conclusion scale denominator a G G' hS polynomial_bound_implies_main merge jacobian_like_matrix input h_input quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_sigma_bound h_coeff_2 h_bound_32 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_delta_nonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := quadratic_plus_two_le_fourth_power (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_denom, h_pres, term_mkjpuf, hpres⟩ :=
    jacobian_like_matrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (upward_closed_field_jacobian_criterion_main_3 hcover (by omega))
  obtain ⟨h_nat_sum_eq, h_sum_bound_7⟩ : ∃ h_nat_sum_eq : ℕ, h_nat_sum_eq = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = height_bound_formula_height_bounds_evaluation G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, three_n_le_gn, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_nat_sum_eq + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨ceil_ratio_k, h_vec_mul_zero_2⟩ : ∃ ceil_ratio_k : ℕ, ceil_ratio_k = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_pos_zero_two := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ three_n_le_gn)
  rw [← h_sum_bound_7, ← hk', ← h_vec_mul_zero_2] at h_pos_zero_two
  have h_root_unity_map : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have z_sub_x_ne_zero := quadratic_le_eight_times_square (g + a)
  obtain ⟨ρ', h_rho_prime_prop, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (non_indep_bounded_is_small ζ φ) (Option σ)
    den num independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n k' e ceil_ratio_k Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (height_le_mono h_denom (by omega)) (fun l => height_le_mono (term_mkjpuf l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have rho_lower_bound : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact exponential_min_lower_bound (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_rho_prime_prop hδ h_pos_zero_two
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G ceil_ratio_k * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_num_ne_zero : (0 : ℝ) < card γ + 3 := by positivity
  have b_pos_x : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_delta_bound_2 : 0 < ρ := by rw [hρ]; positivity
  have rho_cont_diff : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have card_rho_bound : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_num_ne_zero).mp h1
    linarith
  have h_delta_le_rho_delta : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ b_pos_x).mp h1
    linarith
  have boolean_weight : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_k_delta_bound : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 h_delta_nonneg.le]
  refine ⟨ρ, rho_lower_bound, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_nat_sum_eq) (G ceil_ratio_k) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_bound_32 ?_ hN h_polynomial_bound ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) boolean_weight (by omega) h_k_delta_bound h_delta_bound_2 rho_cont_diff card_rho_bound h_delta_le_rho_delta⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_nat_sum_eq den cof num hn hW hpres (by omega)
      (upward_closed_field_jacobian_criterion_main_3 hcover (by omega)) (height_le_mono h_denom (by omega))
      (height_le_mono h_pres (by omega)) (fun l => height_le_mono (term_mkjpuf l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ left_kernel_of_one_minus_eps hc ht' h_threshold_pos
    have hcov := upward_closed_field_jacobian_criterion_main_3 hcover (show g ≤ g + a by omega)
    have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left j_squared_eq_neg_one (by linarith)
    have h_nonneg_prod_2 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this j_squared_eq_neg_one
    rw [hH]
    exact ⟨fun f i => poly_ratio_height_bound quot (hcov.2.2.1 f i) hcov.1 hcard left_kernel_of_one_minus_eps c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_nonneg_prod_2) (h_threshold_pos.trans h_nonneg_prod_2),
      fun f => poly_ratio_height_bound quot (hcov.2.2.2 f) hcov.1 hcard left_kernel_of_one_minus_eps c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_nonneg_prod_2) (h_threshold_pos.trans h_nonneg_prod_2)⟩

end bounded_height_framework.field_jacobian_criterion_main

end
