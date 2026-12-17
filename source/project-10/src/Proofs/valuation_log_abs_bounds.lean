import Proofs.number_field_height_structure
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace valuation_log_abs_bounds
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_le (n : ℤ) : Real.log |(n : ℝ)| ≤ negation_vector n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [negation_vector]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem integer_log_equals_real_log (n : ℤ) (h : n ≠ 0) : negation_vector n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold negation_vector; rw [max_eq_right h1]

theorem le_of_log_le (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : negation_vector n ≤ B := by
  rw [integer_log_equals_real_log n h]; exact hB

theorem p_adic_pow_le_mul (x : ℤ) (k : ℕ) : negation_vector (x ^ k) ≤ k * negation_vector x := by
  induction k with
  | zero => simp [negation_vector]
  | succ k ih =>
    rw [pow_succ]
    have := p_adic_mul_le_add (x ^ k) x
    push_cast
    linarith

theorem valuation_product_bound_valuation_log_abs_bounds (a b c e f : ℤ) : negation_vector (a * b * c * e * f) ≤ negation_vector a + negation_vector b + negation_vector c + negation_vector e + negation_vector f := by
  have := p_adic_mul_le_add (a * b * c * e) f
  have := p_adic_mul_le_add (a * b * c) e
  have := p_adic_mul_le_add (a * b) c
  have := p_adic_mul_le_add a b
  linarith

theorem product_nonvanishing_implies_reduced_nonvanishing {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end valuation_log_abs_bounds

open valuation_log_abs_bounds in
theorem main_height_bound_from_hypothesis : hypothesis_implies_main_height_bound := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, log_house (x * y) ≤ log_house x + log_house y := fun x y => (hL F x y).1
  have h_log_norm_bound_2 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ log_abs_norm_algebraic_height_and_house_bound x ∧ log_abs_norm_algebraic_height_and_house_bound x ≤ finrank ℚ F * log_house x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have h_norm_mul_add : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → log_abs_norm_algebraic_height_and_house_bound (x * y) = log_abs_norm_algebraic_height_and_house_bound x + log_abs_norm_algebraic_height_and_house_bound y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, log_house (n : 𝓞 F) = negation_vector n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have complexification_tensor_lift : (1 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_r_ne_zero : (r : ℝ) ≠ 0 := by positivity
  have pred_trace : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ h_r_ne_zero
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have height_of_pair_u_one : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg height_of_finite_family_nonneg (sub_nonneg.mpr norm_inv_two_real_le_one)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have nonzero_weight_existence_main_implication_chains_2 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [base_degree_bound_algebraic_height_and_house_bound]; push_cast; ring
  have hcF : (extended_degree_bound (finrank ℚ F) r : ℝ) =
      100 * ((base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [extended_degree_bound]; push_cast; ring
  have valuation_descend : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have h_degree_le_base : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have h_r_le_r_pow4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have r_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_etale_field : (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) ≤ (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F :=
    le_mul_of_one_le_right (by positivity) complexification_tensor_lift
  have apply_field : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F) := by positivity
  have r_pow_four_le : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right r_nonneg complexification_tensor_lift
  have ball_in_set : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_r_le_r_pow4 hD.le
  have h_degree_bound_21 : (extended_degree_bound (finrank ℚ F) r : ℝ) ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F := by
    exact le_mul_of_one_le_right (by positivity) complexification_tensor_lift
  have h_sum_nonneg : (0 : ℝ) ≤ diophantine_approximation_height_bounds.ht X := le_trans (by positivity) hh

  have h_d_nonempty : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have l_pos : (0 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F := by linarith
  have fourier_parity : (1 : ℝ) ≤ (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, quadratic_form_bound_by_rank, omega1_relation⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold number_field_structure_algebraic_height_and_house_bound.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ quadratic_form_bound_by_rank))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero omega1_relation hM1
  have mu_nonzero : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have h_m1_ne_zero : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : solution_vector R index_type_convenience.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have int_matrix_to_rat_integer_matrix_properties : solution_vector R index_type_convenience.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have h_energy_eq_phi : solution_vector R index_type_convenience.teichmuller_product = R.φ := rfl
  have complex_norm_bound : solution_vector R index_type_convenience.opaque_zero_le_t_minus_invR_times_J = ((R.μ * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have idempotent_commutes_with_a : (R.le_add_dup : 𝓞 F) * R.a = R.U * R.a₂ := R.idempotent_commutes_with_a
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [number_field_structure_algebraic_height_and_house_bound.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E)) * idempotent_commutes_with_a
  have map_to_V : solution_vector R index_type_convenience.index_three =
      ((R.μ * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have matrix_dim : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.matrix_dim
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [number_field_structure_algebraic_height_and_house_bound.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E)) * matrix_dim
  have negation_vector_bound_3 : negation_vector R.M₀ ≤ ((finrank ℚ F : ℝ) + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F)) * discr_log_bound_height_bound_monomial_system F :=
    le_of_log_le _ omega1_relation (by have := hB.log_m0_bound; have := hB.gcd; linarith)
  have h_negation_bound_3 : negation_vector R.property_B_monotone_in_R ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hsa hB.aux_bound.1
  have lsb : negation_vector R.eval_sum_poly ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ quadratic_form_bound_by_rank hB.aux_bound_height_house.1
  have neg_bound : negation_vector R.le_add_dup ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hna hB.property_B_monotone_in_R.1
  have negation_vector_le : negation_vector R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hnb hB.eval_sum_poly.1
  have negation_vector_bound : negation_vector R.implies_E ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hnc hB.sc.1
  have h_negation_bound_5 : negation_vector R.M₁ ≤ negation_vector (R.property_B_monotone_in_R ^ r) + negation_vector (R.eval_sum_poly ^ r) + negation_vector R.le_add_dup + negation_vector R.nb + negation_vector R.implies_E :=
    valuation_product_bound_valuation_log_abs_bounds _ _ _ _ _
  have neg_vec_mul_le_add : negation_vector R.μ ≤ negation_vector R.M₀ + negation_vector R.M₁ := p_adic_mul_le_add _ _
  have h_pow_le_mul := p_adic_pow_le_mul R.property_B_monotone_in_R r
  have p_adic_pow_le := p_adic_pow_le_mul R.eval_sum_poly r
  have additive_valuation_geometric_conditions : (r : ℝ) * negation_vector R.property_B_monotone_in_R ≤ r * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_negation_bound_3 (by positivity)
  have scaled_discr_bound : (r : ℝ) * negation_vector R.eval_sum_poly ≤ r * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : negation_vector (R.μ * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E) ≤
      negation_vector R.μ + negation_vector (R.eval_sum_poly ^ r) + negation_vector R.le_add_dup + negation_vector R.nb + negation_vector R.implies_E := valuation_product_bound_valuation_log_abs_bounds _ _ _ _ _
  have lib : negation_vector (R.μ * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E) ≤
      negation_vector R.μ + negation_vector (R.property_B_monotone_in_R ^ r) + negation_vector R.le_add_dup + negation_vector R.nb + negation_vector R.implies_E := valuation_product_bound_valuation_log_abs_bounds _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F)) * discr_log_bound_height_bound_monomial_system F +
      3 * r * finrank ℚ F * discr_log_bound_height_bound_monomial_system F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  have neg_vec_bound_2 : negation_vector (R.μ * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E) ≤ K := by rw [hK]; linarith
  have h_neg_vec_le : negation_vector (R.μ * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E) ≤ K := by rw [hK]; linarith
  have ha0 : log_house (solution_vector R index_type_convenience.opaque_zero_le_t_minus_invR_times_J) ≤ negation_vector (R.μ * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E) + log_house (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [complex_norm_bound]; exact this
  have corollary_Q : log_house (solution_vector R index_type_convenience.index_three) ≤
      negation_vector (R.μ * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E) + log_house ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [map_to_V]; exact this
  have norm_sup : (finrank ℚ F : ℝ) * log_house (R.a * R.ζ ^ r) ≤ log_abs_norm_algebraic_height_and_house_bound R.a + finrank ℚ F * (r * discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_bound.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (log_abs_norm_algebraic_height_and_house_bound R.a / finrank ℚ F) = log_abs_norm_algebraic_height_and_house_bound R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have exponential_growth_bounds_4 : (finrank ℚ F : ℝ) * log_house ((R.c - R.a) * R.ξ ^ r) ≤
      log_abs_norm_algebraic_height_and_house_bound (R.c - R.a) + finrank ℚ F * (r * discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_bound_height_house.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (log_abs_norm_algebraic_height_and_house_bound (R.c - R.a) / finrank ℚ F) = log_abs_norm_algebraic_height_and_house_bound (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have h_mul_le_left := mul_le_mul_of_nonneg_left ha0 hD.le
  have h_mul_le_mul_3 := mul_le_mul_of_nonneg_left corollary_Q hD.le
  have h_mul_le_4 := mul_le_mul_of_nonneg_left neg_vec_bound_2 hD.le
  have mul_le_scaled := mul_le_mul_of_nonneg_left h_neg_vec_le hD.le
  have commutator_N_a_j := h_log_norm_bound_2 R.a hB.ha
  have frobenius_element := h_log_norm_bound_2 (R.c - R.a) hB.hb
  have star_direction_dichotomy := h_log_norm_bound_2 R.c R.hc
  have twisted_action_on_triple : log_abs_norm_algebraic_height_and_house_bound R.a ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.mul_e2_eq_self hD.le; linarith [commutator_N_a_j.2]
  have ub : log_abs_norm_algebraic_height_and_house_bound (R.c - R.a) ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.tower_function_growth_tower_construction hD.le; linarith [frobenius_element.2]
  have nonunit_shift_preserves_nonunit : log_abs_norm_algebraic_height_and_house_bound R.c ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hB.span_2 hD.le; linarith [star_direction_dichotomy.2]
  have ta := mul_le_mul_of_nonneg_left twisted_action_on_triple height_of_finite_family_nonneg
  have tb := mul_le_mul_of_nonneg_left ub height_of_finite_family_nonneg
  have matrix_product_identity_implication := mul_le_mul_of_nonneg_left nonunit_shift_preserves_nonunit height_of_finite_family_nonneg
  have hU : (∏ j, R.twisted_action_on_triple j ^ ex r j) ≠ 0 := by
    intro h0
    have idempotent_commutes_with_a : (R.le_add_dup : 𝓞 F) * R.a = (∏ j, R.twisted_action_on_triple j ^ ex r j) * R.a₂ := R.idempotent_commutes_with_a
    rw [h0, zero_mul] at idempotent_commutes_with_a
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha idempotent_commutes_with_a
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have matrix_dim : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.matrix_dim
    rw [h0, zero_mul] at matrix_dim
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb matrix_dim
  have hW : (∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j) ≠ 0 := by
    intro h0
    have e_map_i_idempotent : (R.implies_E : 𝓞 F) * R.c = (∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j) * R.c₂ := R.e_map_i_idempotent
    rw [h0, zero_mul] at e_map_i_idempotent
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc e_map_i_idempotent
  have hga := product_nonvanishing_implies_reduced_nonvanishing hU
  have hgb := product_nonvanishing_implies_reduced_nonvanishing hV
  have alg_elem_in_bot_over_alg_closed := product_nonvanishing_implies_reduced_nonvanishing hW
  have norm_height_additive : log_abs_norm_algebraic_height_and_house_bound R.φ = log_abs_norm_algebraic_height_and_house_bound (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) + log_abs_norm_algebraic_height_and_house_bound (∏ j, R.ub j ^ (ex r j - 1)) +
      log_abs_norm_algebraic_height_and_house_bound (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) := by
    show log_abs_norm_algebraic_height_and_house_bound ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))) = _
    rw [h_norm_mul_add _ _ (mul_ne_zero hga hgb) alg_elem_in_bot_over_alg_closed, h_norm_mul_add _ _ hga hgb]
  have sc_from_ack_two := hB.property_B_monotone_in_R.2.2
  have filter_bilinear_form_step := hB.eval_sum_poly.2.2
  have gaussian_sum := hB.sc.2.2
  rw [e2] at sc_from_ack_two filter_bilinear_form_step gaussian_sum
  have max_distance := hB.max_distance
  have implies_E := hB.implies_E
  have h_dist_bound_4 := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨continuous_derivation_structure, intro_hypothesis_5⟩ : ∃ continuous_derivation_structure : ℝ, continuous_derivation_structure = 2 * K + 2 * r * discr_log_bound_height_bound_monomial_system F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) + 3 * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (log_house (solution_vector R index_type_convenience.opaque_zero_le_t_minus_invR_times_J) + log_house (solution_vector R index_type_convenience.index_three)) +
      finrank ℚ F * (δ * diophantine_approximation_height_bounds.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) -
      finrank ℚ F * continuous_derivation_structure ≤ log_abs_norm_algebraic_height_and_house_bound R.φ := by
    rw [intro_hypothesis_5]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right height_of_pair_u_one (by positivity)
  have rank_discr_bound : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * discr_log_bound_height_bound_monomial_system F :=
    le_mul_of_one_le_right (by positivity) complexification_tensor_lift
  have h_r4_rank_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have residue_norm_map : 2 * (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ extended_degree_bound (finrank ℚ F) r := by
    rw [hcF]; linarith
  have homogeneous_dynamical := mul_le_mul_of_nonneg_right residue_norm_map l_pos
  have degree_bound : continuous_derivation_structure ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F := by
    rw [intro_hypothesis_5, hK]; linarith
  have mul_le_mul_result := mul_le_mul_of_nonneg_left degree_bound hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero mu_nonzero h_m1_ne_zero) R.hc
  · rw [int_matrix_to_rat_integer_matrix_properties]; exact pow_ne_zero _ mu_nonzero
  ·
    have h1 : log_abs_norm_algebraic_height_and_house_bound (solution_vector R index_type_convenience.c) ≤ negation_vector (Algebra.norm ℤ (solution_vector R index_type_convenience.c)) := log_abs_le _
    rw [zc, h_norm_mul_add _ _ (mul_ne_zero mu_nonzero h_m1_ne_zero) R.hc] at h1
    have h2 := (h_log_norm_bound_2 _ (mul_ne_zero mu_nonzero h_m1_ne_zero)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : log_abs_norm_algebraic_height_and_house_bound R.φ ≤ negation_vector (Algebra.norm ℤ (solution_vector R index_type_convenience.teichmuller_product)) := by rw [h_energy_eq_phi]; exact log_abs_le _
    rw [nonzero_weight_existence_main_implication_chains_2]; linarith
  ·
    have h1 : negation_vector (Algebra.norm ℤ (solution_vector R index_type_convenience.teichmuller_product)) ≤ finrank ℚ F * log_house R.φ := by
      rw [h_energy_eq_phi]; exact norm_le_finrank_mul_height _
    have h2 : log_house R.φ ≤ log_house (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) + log_house (∏ j, R.ub j ^ (ex r j - 1)) +
        log_house (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))
      have := Lmul (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show log_house ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))) ≤ _
      linarith
    have bound_q_P : log_house (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) ≤ log_house R.a + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F :=
      hB.property_B_monotone_in_R.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have block_count_with_ceil : log_house (∏ j, R.ub j ^ (ex r j - 1)) ≤ log_house (R.c - R.a) + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F :=
      hB.eval_sum_poly.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gap_expression : log_house (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) ≤ log_house R.c + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have h_degree_discr_eq : (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F =
        100 * ((base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F)) +
        100 * ((r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F) := by rw [hcF]; ring
    have hLE : discr_log_bound_height_bound_monomial_system F ≤ (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_left l_pos fourier_parity
    have Q : log_house (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) + log_house (∏ j, R.ub j ^ (ex r j - 1)) +
        log_house (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) ≤ 10 * diophantine_approximation_height_bounds.ht X := by
      have := hB.mul_e2_eq_self; have := hB.tower_function_growth_tower_construction; have := hB.span_2
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end bounded_height_framework.F
