import Proofs.inductive_framework_bounds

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

private theorem lift_linear_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') (y : ℕ) :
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
  have h := lift_linear_bound hS y
  nlinarith

private theorem lift_double_iterate_lower_bound {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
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

private theorem iterated_exponential_bound_on_growth_function {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (lift_double_iterate_lower_bound hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (lift_linear_bound hS y)))

private theorem mean_log_abs_norm_zero (F : Type) [Field F] [NumberField F] : local_height_weight (0 : 𝓞 F) = 0 := by
  simp [local_height_weight, bounded_height_framework.negation_vector]

theorem base_to_prime_implication : step_base_to_main := by
  intro h_closed_bound a G G' hS h_nondeg_jacobian_lift ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_y_def_5
  set b := y + k with b_def_2
  set c := 4 * k with h_c_def_2
  have hc : 0 < c := by omega
  have diophantine_approximation_property_holds_integral_extension_auto : k ≤ b := by omega
  have h_log_le_sub_one_2 : k ≤ c * b := diophantine_approximation_property_holds_integral_extension_auto.trans (Nat.le_mul_of_pos_left b hc)
  have y_hyp : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := iterated_exponential_bound_on_growth_function hS hk
  set Q : ℕ := (c * b + 2) ^ G y with def_q
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M group_action_jet_smoothness hz hr hg hM h_main_3
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, analyticity_hyp⟩ := h_closed_bound F
  have complexification_tensor_lift : 1 ≤ height_bound_threshold (G y) F := (analyticity_hyp (G y)).1
  have hmono : height_bound_threshold (G y) F ≤ height_bound_threshold (G' y) F := (analyticity_hyp (G y)).2.2 _ (pointwise_domination hS y)
  have h_mul_le_succ := scale _ group_action_jet_smoothness
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_c_def_2]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_period_domain_exists : J ≤ c * J := by nlinarith
  have h_dim_bound : (k : ℝ) ≤ b := by exact_mod_cast diophantine_approximation_property_holds_integral_extension_auto
  have k_div_r_nonneg : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_height_error_eq : ((c * b + 2 : ℕ) : ℝ) ^ G y * height_bound_threshold (G y) F ≤ c * J := by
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
      refine ⟨⟨((hr i).1).trans h_log_le_sub_one_2, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ log_house ((r i).coeff a) := bounded_height_framework.height_bound_monomial_system.height_nonneg_height_bounds_and_polynomial_evaluation _
      have h2 : (Q : ℝ) * log_house ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_period_domain_exists)
    (fun j hj => by
      obtain ⟨hg1, h_diag_bound, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_log_le_sub_one_2, fun h0 => ?_, div_nonneg h_diag_bound hcpos.le, ?_⟩
      · rw [h0, mean_log_abs_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (local_height_weight (z (u j)) / (c * J)) = (g j * (local_height_weight (z (u j)) / J)) / c := by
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
  exact ⟨p, hp, σ, h_mem_filter_snd, lt_of_le_of_lt h_log_le_sub_one_2 hkp, fun P hP =>
    h_ideal_membership_2 P (bounded_height_framework.height_bound_implications.Core.null_monotone_in_parameters_core_diophantine_approximation p _ n h_log_le_sub_one_2 hcpos _ _ γ _ s hP)⟩

end bounded_height_framework.field_jacobian_criterion_main
