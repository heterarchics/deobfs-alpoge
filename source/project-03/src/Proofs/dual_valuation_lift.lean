module
public import Proofs.dual_lift_valuations

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F]

private lemma valuation_lift_exists {s : ultrametric_data} {v : Valuation F ℝ≥0} (boolean_component_weight : dual_place_compatibility s v) (x : F) :
    ∃ a : dual_algebraic_closure_Q, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, pi_ne_zero_2, -, hK⟩ := boolean_component_weight.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n pi_ne_zero_2), fun h => absurd h hx⟩⟩

private lemma valuation_bound_transfer_dual_lift_valuations {s : ultrametric_data} {v : Valuation F ℝ≥0} (boolean_component_weight : dual_place_compatibility s v) {c e : dual_algebraic_closure_Q} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap dual_algebraic_closure_Q F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap dual_algebraic_closure_Q F e) + algebraMap dual_algebraic_closure_Q F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [boolean_component_weight.const]; exact he))

private lemma nnreal_product_eq_one {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem dual_lift_main : dual_lift_approximation_step := by
  classical
  intro h_witness_70 _ h_weighted_bound_3 F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have h_poly_coeff_nonneg : ∀ x : dual_algebraic_closure_Q, x ≠ 0 → algebraMap dual_algebraic_closure_Q F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap dual_algebraic_closure_Q F)).2 hx
  obtain ⟨a, ha, ha0⟩ := valuation_lift_exists hP ψ
  have a_ne_zero_2 : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, corollary_Q⟩ := valuation_lift_exists hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap dual_algebraic_closure_Q F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [corollary_Q.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap dual_algebraic_closure_Q F b, by rw [mul_div_cancel₀ _ (h_poly_coeff_nonneg b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have analytic_at_zero : v (ψ / algebraMap dual_algebraic_closure_Q F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have weight_submodule_mem : v (algebraMap dual_algebraic_closure_Q F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := h_weighted_bound_3 F s v g T {u, ψ / algebraMap dual_algebraic_closure_Q F a, algebraMap dual_algebraic_closure_Q F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨property_N, prop_n, hau⟩ := hS u (by simp)
  obtain ⟨a1, h_imag_part_ineq, imaginary_part_inequality⟩ := hS (ψ / algebraMap dual_algebraic_closure_Q F a) (by simp)
  obtain ⟨a2, h_a2, main_implication_one_holds_number_theoretic_transfer⟩ := hS (algebraMap dual_algebraic_closure_Q F a / ψ) (by simp)
  have h1 := valuation_bound_transfer_dual_lift_valuations hv' hc1.le h_imag_part_ineq imaginary_part_inequality
  have h2 := valuation_bound_transfer_dual_lift_valuations hv' hc1.le h_a2 main_implication_one_holds_number_theoretic_transfer
  have H_product_rule : v' (ψ / algebraMap dual_algebraic_closure_Q F a) * v' (algebraMap dual_algebraic_closure_Q F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap dual_algebraic_closure_Q F a * (algebraMap dual_algebraic_closure_Q F a / ψ) = 1 by
      field_simp [h_poly_coeff_nonneg a a_ne_zero_2, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := nnreal_product_eq_one h1 h2 H_product_rule
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 a_ne_zero_2)] at h3
    rw [h3, ha]
  have val_of_product_le_r : s.v (b * property_N) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) prop_n : v (f - 1) * s.v property_N ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * property_N) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact val_of_product_le_r.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * property_N) s.prime.pos
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * property_N) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ transition_matrix_existence
  refine ⟨v', _, k, hv', hfr, ?_, hψ', transition_matrix_existence, ?_⟩
  · have key := (h_witness_70 dual_algebraic_closure_Q F g (fun i => (T i - algebraMap dual_algebraic_closure_Q F (t i)) / algebraMap dual_algebraic_closure_Q F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap dual_algebraic_closure_Q F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap dual_algebraic_closure_Q F (t i)) / algebraMap dual_algebraic_closure_Q F c) + algebraMap dual_algebraic_closure_Q F (t i) := by
          rw [Algebra.smul_def]; field_simp [h_poly_coeff_nonneg c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap dual_algebraic_closure_Q F b * u := by linear_combination hwu
    have h_eta : algebraMap dual_algebraic_closure_Q F k ^ s.p = algebraMap dual_algebraic_closure_Q F (1 + b * property_N) := by rw [← map_pow, hk]
    have hK : algebraMap dual_algebraic_closure_Q F (1 + b * property_N) ≠ 0 := h_poly_coeff_nonneg _ hK0
    have : f / algebraMap dual_algebraic_closure_Q F k ^ s.p - 1 =
        algebraMap dual_algebraic_closure_Q F b * (u - algebraMap dual_algebraic_closure_Q F property_N) / algebraMap dual_algebraic_closure_Q F (1 + b * property_N) := by
      rw [h_eta, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end bounded_height_framework.gaussian_theta_transformations.Dual.Lift
