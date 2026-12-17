import Mathlib

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.weight_space_embedding

theorem sum_bound_by_fourth_power {h h' R β U P : ℝ} (h_beta_3 : 0 ≤ β) (upper_sub : 0 ≤ U) (poly_q : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (g_inverse_lipschitz : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u poly_q
  have weight_div_mul_left : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U upper_sub]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (weight_div_mul_left (by linarith))
  have a3 := g_inverse_lipschitz.trans (weight_div_mul_left (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [weight_div_mul_left a2, weight_div_mul_left s0, weight_div_mul_left (weight_div_mul_left s0)]))
  linarith [weight_div_mul_left s0, weight_div_mul_left (weight_div_mul_left s0), weight_div_mul_left (weight_div_mul_left (weight_div_mul_left s0))]

theorem rational_num_bound {h h' hM L s σ δ U W Y lL sigma_embedding_s_component action_preserves_C H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h_zero_smul : 0 ≤ L) (beta_representation_prop : 1 ≤ U) (vanishing_propagation : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (h_witness_18 : s ≤ δ) (intermediate_field_witness : 1 ≤ δ) (h_delta_upper : δ ≤ U * X) (evaluation_structure_derivation_wronskian_galois_invariance : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : sigma_embedding_s_component ≤ 2) (cH : action_preserves_C ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (q_bracket_bound : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (pm_identity : 2 * c + 2 + 1 ≤ Q) (ev_negation_identity : U + 1 ≤ Q)
    (e1 : L ≤ sigma_embedding_s_component * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (eventually_property_c_at_top : hM ≤ U * (h' + 1))
    (g_inverse_lipschitz : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (action_preserves_C + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have upper_sub : 0 ≤ U := by linarith
  have span_of_bilinear_pair : 1 ≤ X := by linarith
  have submonoid_of_integrality : U ≤ U ^ 3 := le_self_pow₀ beta_representation_prop three_ne_zero
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left evaluation_structure_derivation_wronskian_galois_invariance upper_sub, le_mul_of_one_le_left H0 beta_representation_prop]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) span_of_bilinear_pair
  generalize U * X = D at h_delta_upper d1 d2
  have D1 : 1 ≤ D := intermediate_field_witness.trans h_delta_upper
  have g_at_base : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) pm_identity))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) h_delta_upper _).trans (pow_le_pow_right₀ D1 (by omega))) vanishing_propagation
  have eta2_over_eta3_cubed : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have analytic_zeta_polynomial_dependence_result : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h_delta_upper 2
  generalize D ^ (2 * c + 2) = G at g_at_base g1 g2
  generalize (Q * X : ℝ) ^ Q = T at g_at_base
  have h_main_conjunction : 1 ≤ G := by linarith
  have one_le_y_x : Y ≤ W * G := (le_mul_of_one_le_left covering_property_fast_growing_bounds_algebraic intermediate_field_witness).trans g2
  have w_is_grade_zero : 0 ≤ W * G := covering_property_fast_growing_bounds_algebraic.trans one_le_y_x
  have h_remaining_16 : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (h_witness_18.trans h_delta_upper) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have integer_matrix_one := mul_le_mul_of_nonneg_left (add_le_add (h_remaining_16 lL (by linarith)) ((mul_le_mul_of_nonneg_right h_witness_18 covering_property_fast_growing_bounds_algebraic).trans g2)) (upper_sub.trans submonoid_of_integrality)
  have total_scale := h_remaining_16 ((3 * (H + U) + 1) / 4) (by linarith)
  have power_p_minus_one_in_closure := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have four_vector_interleave := mul_le_mul submonoid_of_integrality one_le_y_x covering_property_fast_growing_bounds_algebraic (upper_sub.trans submonoid_of_integrality)
  have convexity_bound := le_mul_of_one_le_left covering_property_fast_growing_bounds_algebraic beta_representation_prop
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have matrix_right_inverse : sigma_embedding_s_component * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [one_point_weighted_sum_probabilistic_independence_bounds]; linarith
  have matrix_left_inverse : Y + δ ^ 2 ≤ Z := by rw [one_point_weighted_sum_probabilistic_independence_bounds]; linarith
  have unit_shift_lemma : U * Y + δ + action_preserves_C + U ≤ Z := by rw [one_point_weighted_sum_probabilistic_independence_bounds]; linarith
  have pair_four_eq_neg_2 : 2 * U * β * Z ≤ T := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right q_bracket_bound (by linarith)).trans g_at_base
  have bounded_height_and_index : 1 ≤ Z := by linarith [one_le_pow₀ intermediate_field_witness (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have poly_q : 1 ≤ P := by linarith
  have ultrafilter_limit_structure_probabilistic_independence_bounds_3 : U ≤ P := by linarith
  have h_beta_le_iterate : 1 ≤ β := by linarith [one_le_pow₀ poly_q (n := 4)]
  have spec_condition_a : 0 ≤ h + h' + L := by linarith
  have index_three : 0 ≤ (h + h' + L) / β := by positivity
  have bound_iterated : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ spec_condition_a) (upper_sub.trans submonoid_of_integrality)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) index_three))
  have k_leq_R_bound : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 g_inverse_lipschitz index_three bound_iterated k_leq_R_bound
  have card_le_two_pow_T := mul_le_mul_of_nonneg_right ultrafilter_limit_structure_probabilistic_independence_bounds_3 index_three
  have block_matrix_assembly := mul_le_mul_of_nonneg_right ultrafilter_limit_structure_probabilistic_independence_bounds_3 h1
  have le_two_pow_T := mul_nonneg upper_sub index_three
  have poly_struct_invariance := mul_nonneg upper_sub h1
  have r := sum_bound_by_fourth_power (U := Z) index_three (by linarith) poly_q (hβ ▸ k_leq_R_bound) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) upper_sub).trans (mul_le_mul_of_nonneg_right ultrafilter_limit_structure_probabilistic_independence_bounds_3 (by linarith))))
    (g_inverse_lipschitz.trans ((mul_le_mul_of_nonneg_left (by linarith) upper_sub).trans (mul_le_mul_of_nonneg_right ultrafilter_limit_structure_probabilistic_independence_bounds_3 (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le h_beta_le_iterate bounded_height_and_index
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) beta_representation_prop
  have minimum_exponential_sum_implies_zero_derivative := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) upper_sub
  exact ⟨by linarith, by linarith⟩
end diophantine_approximation_bounds_7.weight_space_embedding
