import Proofs.field_jacobian_criterion_3

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

namespace finite_place_exponential_bound

theorem finite_place_natural_number_bound {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) : P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem finite_place_product_formula_finite_place_exponential_bound {F : Type} [Field F] [NumberField F] (h_prob : finite_place_value_bounds) (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_prob F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')


theorem place_bound_with_exponential {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_prob : finite_place_value_bounds) (algebra_map_injective_2 : residue_char_property) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧ (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (local_height_contribution_field_jacobian_criterion_main_2 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_pow_bound_3, -, h_rat_between⟩ := algebra_map_injective_2 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with card_def_2
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_rat_between
  set E : ℝ := Real.exp (e P * Real.log N) with h_e_def_2
  have h_b_le_e : P (algebraMap k F π) * E = 1 := by
    rw [h_e_def_2, ← he]; exact finite_place_product_formula_finite_place_exponential_bound h_prob P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_b_le_e, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have h_q_in_omega_set : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have H_product_rule : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (finite_place_natural_number_bound P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq h_q_in_omega_set h_pow_bound_3
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have reduce_polynomial_identity_to_S : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_prob F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at reduce_polynomial_identity_to_S
      have h_sq_bound_2 : Real.exp (local_height_contribution_field_jacobian_criterion_main_2 d x₀ e P) = E * N⁻¹ := by
        simp only [local_height_contribution_field_jacobian_criterion_main_2, h, hc, and_self, ite_true]
        rw [← card_def_2, h_e_def_2, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_sq_bound_2, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) = P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right reduce_polynomial_identity_to_S (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_sq_bound_2 : local_height_contribution_field_jacobian_criterion_main_2 d x₀ e P = e P * Real.log N := by
        simp only [local_height_contribution_field_jacobian_criterion_main_2, h, hc, ite_true, ite_false]; ring
      rw [h_sq_bound_2, ← h_e_def_2, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (finite_place_natural_number_bound P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_num_ne_zero : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_sq_bound_2 : Real.exp (local_height_contribution_field_jacobian_criterion_main_2 d x₀ e P) = E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [local_height_contribution_field_jacobian_criterion_main_2, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_num_ne_zero,
        Real.exp_log hpos, ← card_def_2, h_e_def_2]
      ring
    rw [hmax] at hA
    rw [h_sq_bound_2, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end finite_place_exponential_bound

open finite_place_exponential_bound in
theorem module_instance_field_jacobian_criterion_main : finite_place_exponential_bound := by
  intro theta_in_nonunits h_prob algebra_map_injective_2 h_k h_tau_3 hTS h_finrank_le_s k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (theta_in_nonunits k F (algebraMap k F)).1
  choose π hπ using (theta_in_nonunits k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : place_order_realization_field_jacobian_criterion_main_2 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_finrank_le_s k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, local_height_contribution_field_jacobian_criterion_main_2 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_tau_3 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' effective_transfer_hyp h_intro_b hc hsym
    have hw' : w' = w P := (theta_in_nonunits k F (algebraMap k F)).2.1 P w' (w P) effective_transfer_hyp (hw P)
    subst hw'
    have pi_ne_zero_2 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_k k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P) (hπ (w P)) h_intro_b hc hsym
    exact place_bound_with_exponential h_prob algebra_map_injective_2 d x₀ (sc_bound_coefficient x₀ u) e P (π (w P)) ((map_ne_zero _).2 pi_ne_zero_2) rfl hA hB

end bounded_height_framework.field_jacobian_criterion_main
