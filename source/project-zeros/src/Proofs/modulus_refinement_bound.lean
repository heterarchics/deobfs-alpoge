module

public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.modulus_refinement_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem threshold_at_least_two_modulus_refinement_bounds {sc : sieve_parameter_context} (hT : sieve_condition sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold sieve_condition at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem floor_bound_from_product {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem natural_number_log_bound {sc : sieve_parameter_context} (hT : sieve_condition sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have iterated_tower_bounds_2 := threshold_at_least_two_modulus_refinement_bounds hT
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have t_plus_s1_ne : 1 ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem refined_modulus_construction {sc : sieve_parameter_context} (hT : sieve_condition sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (saturation_connectedness_transfer : σ ⊕ σ → ℕ) [∀ s, NeZero (saturation_connectedness_transfer s)]
    (h_matrix_eq_3 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ saturation_connectedness_transfer s)
    (h_equivariance_2 : ∀ s, lo ≤ Real.log (saturation_connectedness_transfer s) ∧ Real.log (saturation_connectedness_transfer s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (saturation_connectedness_transfer (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (saturation_connectedness_transfer (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have iterated_tower_bounds_2 := threshold_at_least_two_modulus_refinement_bounds hT
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have house_pow_le_pow_house : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    iterated_tower_bounds_2.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ analytic_approx hk))
  have h_log_height_nonneg_4 : 0 < Real.exp U := Real.exp_pos U
  have field_descent_to_polynomial : 0 < sc.T ^ 5 := pow_pos valuation_subring_integral 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ field_descent_to_polynomial.ne'
  have log_height_nonneg : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg h_log_height_nonneg_4.le field_descent_to_polynomial.le
  have h_equivariance_ge_one : ∀ s, (1 : ℝ) ≤ saturation_connectedness_transfer s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_exp_bound_6 : ∀ s, (saturation_connectedness_transfer s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < saturation_connectedness_transfer s := by linarith [h_equivariance_ge_one s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos valuation_subring_integral 10)), Real.log_mul h0.ne' (pow_pos valuation_subring_integral 10).ne',
      Real.log_pow]
    push_cast
    linarith [(h_equivariance_2 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [integral_valued_implies_bounded_denominator α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos valuation_subring_integral 30)), Real.log_mul h0.ne' (pow_pos valuation_subring_integral 30).ne',
      Real.log_pow]
    push_cast
    linarith [tail_in_u α]
  have exp_upper_bound_5 : ∀ s, (saturation_connectedness_transfer s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ field_descent_to_polynomial
    rw [hY]
    calc (saturation_connectedness_transfer s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = saturation_connectedness_transfer s * sc.T ^ 10 := by ring
      _ ≤ _ := h_exp_bound_6 s
  have frobenius_power_eq : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ field_descent_to_polynomial
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have h_q_exists_3 : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (integral_valued_implies_bounded_denominator α) (one_le_pow₀ analytic_approx)
  have h_one_le_equiv_t4 : ∀ s, (1 : ℝ) ≤ saturation_connectedness_transfer s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (h_equivariance_ge_one s) (one_le_pow₀ analytic_approx)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    floor_bound_from_product (h_q_exists_3 α) (house_pow_le_pow_house 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    floor_bound_from_product (h_q_exists_3 α) (house_pow_le_pow_house 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := frobenius_power_eq α)
  have image_bound : ∀ s, (saturation_connectedness_transfer s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    floor_bound_from_product (h_equivariance_ge_one s) (house_pow_le_pow_house 10 (by norm_num)) (h_exp_bound_6 s)
  have h_commute_2 : ∀ s, (saturation_connectedness_transfer s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    floor_bound_from_product (h_equivariance_ge_one s) (house_pow_le_pow_house 5 (by norm_num)) (exp_upper_bound_5 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, h_q_exists_3 α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, h_q_exists_3 α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, h_q_exists_3 α]
  have h_r_bound_le_qy : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, h_q_exists_3 α]
  have h_card_sum_bound_2 : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ 5) log_height_nonneg
    linarith
  have h_log_x_ge_one : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le h_log_height_nonneg_4.le)).trans_eq (Real.log_exp U)
  have h_log_y_eq : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le log_height_nonneg).trans h_card_sum_bound_2)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (h_equivariance_2 _).1.trans (Real.log_le_log (by linarith [h_equivariance_ge_one (Sum.inl α)]) (image_bound _)), h_log_x_ge_one, hD α,
    (h_equivariance_2 _).1.trans (Real.log_le_log (by linarith [h_equivariance_ge_one (Sum.inl α)]) (h_commute_2 _)), h_log_y_eq, ?_, ?_, ?_⟩
  · refine floor_bound_from_product (one_le_mul_of_one_le_of_one_le h_r_bound_le_qy (one_le_pow₀ analytic_approx)) iterated_tower_bounds_2 ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le log_height_nonneg) field_descent_to_polynomial.le
      _ = Real.exp U := hY
  · refine floor_bound_from_product (h_one_le_equiv_t4 _) (house_pow_le_pow_house 6 (by norm_num)) ?_
    calc (saturation_connectedness_transfer (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = saturation_connectedness_transfer (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := h_exp_bound_6 _
  · refine floor_bound_from_product (h_one_le_equiv_t4 _) iterated_tower_bounds_2 ?_
    calc (saturation_connectedness_transfer (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = saturation_connectedness_transfer (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := exp_upper_bound_5 _

end spectral_character_approximation.zmod_equidistribution_main.modulus_refinement_bounds
