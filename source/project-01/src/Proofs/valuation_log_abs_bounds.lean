import Proofs.number_field_height_structure
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework_2.F
open NumberField Module bounded_height_framework_2.number_field_data
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace valuation_log_abs_bounds
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_le (n : ℤ) : Real.log |(n : ℝ)| ≤ iterate_F_R n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [iterate_F_R]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem eq_log_abs_valuation_log_abs_bounds (n : ℤ) (h : n ≠ 0) : iterate_F_R n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold iterate_F_R; rw [max_eq_right h1]

theorem le_of_log_le (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : iterate_F_R n ≤ B := by
  rw [eq_log_abs_valuation_log_abs_bounds n h]; exact hB

theorem p_adic_pow_le_mul (x : ℤ) (k : ℕ) : iterate_F_R (x ^ k) ≤ k * iterate_F_R x := by
  induction k with
  | zero => simp [iterate_F_R]
  | succ k ih =>
    rw [pow_succ]
    have := log_height_mul_le_add_gaussian_theta_transformations_3 (x ^ k) x
    push_cast
    linarith

theorem valuation_product_bound_valuation_log_abs_bounds (a b c e f : ℤ) : iterate_F_R (a * b * c * e * f) ≤ iterate_F_R a + iterate_F_R b + iterate_F_R c + iterate_F_R e + iterate_F_R f := by
  have := log_height_mul_le_add_gaussian_theta_transformations_3 (a * b * c * e) f
  have := log_height_mul_le_add_gaussian_theta_transformations_3 (a * b * c) e
  have := log_height_mul_le_add_gaussian_theta_transformations_3 (a * b) c
  have := log_height_mul_le_add_gaussian_theta_transformations_3 a b
  linarith

theorem nonzero_pair_under_condition {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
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
  have h_log_norm_bound_4 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ mean_log_abs_norm x ∧ mean_log_abs_norm x ≤ finrank ℚ F * log_house x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have h_norm_mul_add : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → mean_log_abs_norm (x * y) = mean_log_abs_norm x + mean_log_abs_norm y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, log_house (n : 𝓞 F) = iterate_F_R n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have complexification_tensor_lift_2 : (1 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_r_ne_zero_2 : (r : ℝ) ≠ 0 := by positivity
  have pred_trace : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ h_r_ne_zero_2
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have height_of_pair_u_one : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg height_of_finite_family_nonneg (sub_nonneg.mpr norm_inv_two_real_le_one)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have nonzero_weight_existence_main_implication_chains_2 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (dim_bound_b_combined (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [dim_bound_b_combined]; push_cast; ring
  have hcF : (extended_degree_bound (finrank ℚ F) r : ℝ) =
      100 * ((dim_bound_b_combined (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [extended_degree_bound]; push_cast; ring
  have valuation_descend : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have h_degree_le_base : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (dim_bound_b_combined (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have h_r_le_r_pow4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have r_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_etale_field : (dim_bound_b_combined (finrank ℚ F) : ℝ) ≤ (dim_bound_b_combined (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F :=
    le_mul_of_one_le_right (by positivity) complexification_tensor_lift_2
  have apply_field : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F) := by positivity
  have r_pow_four_le : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right r_nonneg complexification_tensor_lift_2
  have ball_in_set : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_r_le_r_pow4 hD.le
  have h_degree_bound_44 : (extended_degree_bound (finrank ℚ F) r : ℝ) ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F := by
    exact le_mul_of_one_le_right (by positivity) complexification_tensor_lift_2
  have h_sum_nonneg_2 : (0 : ℝ) ≤ diophantine_approximation_height_bounds.ht X := le_trans (by positivity) hh

  have h_d_nonempty : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have l_pos : (0 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F := by linarith
  have fourier_parity : (1 : ℝ) ≤ (dim_bound_b_combined (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, quadratic_form_bound_by_rank, omega1_relation⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold solution_constraints_structure.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ quadratic_form_bound_by_rank))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero omega1_relation hM1
  have mu_nonzero : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have h_m1_ne_zero : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : solution_vector R finite_index_full_lattice.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have int_matrix_to_rat_integer_matrix_properties : solution_vector R finite_index_full_lattice.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have h_energy_eq_phi : solution_vector R finite_index_full_lattice.teichmuller_product = R.φ := rfl
  have complex_norm_bound : solution_vector R finite_index_full_lattice.coefficient_zero_on_inr = ((R.μ * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have a_prime_decomposition : (R.nonarchimedean_valuation_sum_bound : 𝓞 F) * R.a = R.U * R.a₂ := R.a_prime_decomposition
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [solution_constraints_structure.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.pointwise_subset_of_family_eq : 𝓞 F) ^ r * R.nb * R.primrec_composition_preserves_relation)) * a_prime_decomposition
  have integral_root_selector : solution_vector R finite_index_full_lattice.index_three =
      ((R.μ * R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have b_prime_decomposition : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.b_prime_decomposition
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [solution_constraints_structure.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.multi_index_sub_add_single : 𝓞 F) ^ r * R.nonarchimedean_valuation_sum_bound * R.primrec_composition_preserves_relation)) * b_prime_decomposition
  have negation_vector_bound_2 : iterate_F_R R.M₀ ≤ ((finrank ℚ F : ℝ) + dim_bound_b_combined (finrank ℚ F)) * discr_log_bound_height_bound_monomial_system F :=
    le_of_log_le _ omega1_relation (by have := hB.log_m0_bound; have := hB.gcd; linarith)
  have h_negation_bound_3 : iterate_F_R R.multi_index_sub_add_single ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hsa hB.aux_bound_3.1
  have lsb : iterate_F_R R.pointwise_subset_of_family_eq ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ quadratic_form_bound_by_rank hB.aux_bound_height_house.1
  have neg_bound : iterate_F_R R.nonarchimedean_valuation_sum_bound ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hna hB.multi_index_sub_add_single.1
  have negation_vector_le : iterate_F_R R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hnb hB.pointwise_subset_of_family_eq.1
  have negation_vector_bound : iterate_F_R R.primrec_composition_preserves_relation ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := le_of_log_le _ hnc hB.sc.1
  have h_negation_bound_5 : iterate_F_R R.M₁ ≤ iterate_F_R (R.multi_index_sub_add_single ^ r) + iterate_F_R (R.pointwise_subset_of_family_eq ^ r) + iterate_F_R R.nonarchimedean_valuation_sum_bound + iterate_F_R R.nb + iterate_F_R R.primrec_composition_preserves_relation :=
    valuation_product_bound_valuation_log_abs_bounds _ _ _ _ _
  have neg_vec_mul_le_add : iterate_F_R R.μ ≤ iterate_F_R R.M₀ + iterate_F_R R.M₁ := log_height_mul_le_add_gaussian_theta_transformations_3 _ _
  have h_pow_le_mul_2 := p_adic_pow_le_mul R.multi_index_sub_add_single r
  have p_adic_pow_le := p_adic_pow_le_mul R.pointwise_subset_of_family_eq r
  have additive_valuation_geometric_conditions : (r : ℝ) * iterate_F_R R.multi_index_sub_add_single ≤ r * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_negation_bound_3 (by positivity)
  have scaled_discr_bound : (r : ℝ) * iterate_F_R R.pointwise_subset_of_family_eq ≤ r * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : iterate_F_R (R.μ * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation) ≤
      iterate_F_R R.μ + iterate_F_R (R.pointwise_subset_of_family_eq ^ r) + iterate_F_R R.nonarchimedean_valuation_sum_bound + iterate_F_R R.nb + iterate_F_R R.primrec_composition_preserves_relation := valuation_product_bound_valuation_log_abs_bounds _ _ _ _ _
  have lib : iterate_F_R (R.μ * R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation) ≤
      iterate_F_R R.μ + iterate_F_R (R.multi_index_sub_add_single ^ r) + iterate_F_R R.nonarchimedean_valuation_sum_bound + iterate_F_R R.nb + iterate_F_R R.primrec_composition_preserves_relation := valuation_product_bound_valuation_log_abs_bounds _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + dim_bound_b_combined (finrank ℚ F)) * discr_log_bound_height_bound_monomial_system F +
      3 * r * finrank ℚ F * discr_log_bound_height_bound_monomial_system F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  have neg_vec_bound : iterate_F_R (R.μ * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation) ≤ K := by rw [hK]; linarith
  have h_neg_vec_le : iterate_F_R (R.μ * R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation) ≤ K := by rw [hK]; linarith
  have ha0 : log_house (solution_vector R finite_index_full_lattice.coefficient_zero_on_inr) ≤ iterate_F_R (R.μ * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation) + log_house (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.pointwise_subset_of_family_eq ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [complex_norm_bound]; exact this
  have corollary_Q : log_house (solution_vector R finite_index_full_lattice.index_three) ≤
      iterate_F_R (R.μ * R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation) + log_house ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.multi_index_sub_add_single ^ r * R.nonarchimedean_valuation_sum_bound * R.nb * R.primrec_composition_preserves_relation : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [integral_root_selector]; exact this
  have operators_norm_bounded_by_delta_seminorm : (finrank ℚ F : ℝ) * log_house (R.a * R.ζ ^ r) ≤ mean_log_abs_norm R.a + finrank ℚ F * (r * discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_bound_3.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (mean_log_abs_norm R.a / finrank ℚ F) = mean_log_abs_norm R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have exponential_growth_bounds_4 : (finrank ℚ F : ℝ) * log_house ((R.c - R.a) * R.ξ ^ r) ≤
      mean_log_abs_norm (R.c - R.a) + finrank ℚ F * (r * discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hB.aux_bound_height_house.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (mean_log_abs_norm (R.c - R.a) / finrank ℚ F) = mean_log_abs_norm (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have h_mul_le_left := mul_le_mul_of_nonneg_left ha0 hD.le
  have h_mul_le_mul_3 := mul_le_mul_of_nonneg_left corollary_Q hD.le
  have h_mul_le_6 := mul_le_mul_of_nonneg_left neg_vec_bound hD.le
  have mul_le_scaled := mul_le_mul_of_nonneg_left h_neg_vec_le hD.le
  have commutator_N_a_j := h_log_norm_bound_4 R.a hB.ha
  have sc_reaches_class := h_log_norm_bound_4 (R.c - R.a) hB.hb
  have is_constructible_curve := h_log_norm_bound_4 R.c R.hc
  have twisted_action_on_triple : mean_log_abs_norm R.a ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.b_prime_anticommutes_with_a hD.le; linarith [commutator_N_a_j.2]
  have ub : mean_log_abs_norm (R.c - R.a) ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.local_pairing_log hD.le; linarith [sc_reaches_class.2]
  have nonunit_shift_preserves_nonunit : mean_log_abs_norm R.c ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hB.span_2 hD.le; linarith [is_constructible_curve.2]
  have ta := mul_le_mul_of_nonneg_left twisted_action_on_triple height_of_finite_family_nonneg
  have tb := mul_le_mul_of_nonneg_left ub height_of_finite_family_nonneg
  have matrix_product_identity_with_ratios := mul_le_mul_of_nonneg_left nonunit_shift_preserves_nonunit height_of_finite_family_nonneg
  have hU : (∏ j, R.twisted_action_on_triple j ^ ex r j) ≠ 0 := by
    intro h0
    have a_prime_decomposition : (R.nonarchimedean_valuation_sum_bound : 𝓞 F) * R.a = (∏ j, R.twisted_action_on_triple j ^ ex r j) * R.a₂ := R.a_prime_decomposition
    rw [h0, zero_mul] at a_prime_decomposition
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha a_prime_decomposition
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have b_prime_decomposition : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.b_prime_decomposition
    rw [h0, zero_mul] at b_prime_decomposition
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb b_prime_decomposition
  have hW : (∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j) ≠ 0 := by
    intro h0
    have aeval_tower_composition_algebra_tower_analytic_eval : (R.primrec_composition_preserves_relation : 𝓞 F) * R.c = (∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j) * R.c₂ := R.aeval_tower_composition_algebra_tower_analytic_eval
    rw [h0, zero_mul] at aeval_tower_composition_algebra_tower_analytic_eval
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc aeval_tower_composition_algebra_tower_analytic_eval
  have hga := nonzero_pair_under_condition hU
  have hgb := nonzero_pair_under_condition hV
  have alg_elem_in_bot_over_alg_closed := nonzero_pair_under_condition hW
  have norm_height_additive : mean_log_abs_norm R.φ = mean_log_abs_norm (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) + mean_log_abs_norm (∏ j, R.ub j ^ (ex r j - 1)) +
      mean_log_abs_norm (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) := by
    show mean_log_abs_norm ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))) = _
    rw [h_norm_mul_add _ _ (mul_ne_zero hga hgb) alg_elem_in_bot_over_alg_closed, h_norm_mul_add _ _ hga hgb]
  have sc_from_ack_two := hB.multi_index_sub_add_single.2.2
  have filter_bilinear_form_step := hB.pointwise_subset_of_family_eq.2.2
  have gaussian_sum := hB.sc.2.2
  rw [e2] at sc_from_ack_two filter_bilinear_form_step gaussian_sum
  have nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := hB.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz
  have primrec_composition_preserves_relation := hB.primrec_composition_preserves_relation
  have h_dist_bound_4 := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨continuous_derivation_structure, intro_hypothesis_12⟩ : ∃ continuous_derivation_structure : ℝ, continuous_derivation_structure = 2 * K + 2 * r * discr_log_bound_height_bound_monomial_system F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) + 3 * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (log_house (solution_vector R finite_index_full_lattice.coefficient_zero_on_inr) + log_house (solution_vector R finite_index_full_lattice.index_three)) +
      finrank ℚ F * (δ * diophantine_approximation_height_bounds.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) -
      finrank ℚ F * continuous_derivation_structure ≤ mean_log_abs_norm R.φ := by
    rw [intro_hypothesis_12]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right height_of_pair_u_one (by positivity)
  have rank_discr_bound : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * discr_log_bound_height_bound_monomial_system F :=
    le_mul_of_one_le_right (by positivity) complexification_tensor_lift_2
  have h_r4_rank_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have homogeneous_dynamical_system : 2 * (dim_bound_b_combined (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ extended_degree_bound (finrank ℚ F) r := by
    rw [hcF]; linarith
  have homogeneous_dynamical := mul_le_mul_of_nonneg_right homogeneous_dynamical_system l_pos
  have degree_bound_2 : continuous_derivation_structure ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F := by
    rw [intro_hypothesis_12, hK]; linarith
  have mul_le_mul_result := mul_le_mul_of_nonneg_left degree_bound_2 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero mu_nonzero h_m1_ne_zero) R.hc
  · rw [int_matrix_to_rat_integer_matrix_properties]; exact pow_ne_zero _ mu_nonzero
  ·
    have h1 : mean_log_abs_norm (solution_vector R finite_index_full_lattice.c) ≤ iterate_F_R (Algebra.norm ℤ (solution_vector R finite_index_full_lattice.c)) := log_abs_le _
    rw [zc, h_norm_mul_add _ _ (mul_ne_zero mu_nonzero h_m1_ne_zero) R.hc] at h1
    have h2 := (h_log_norm_bound_4 _ (mul_ne_zero mu_nonzero h_m1_ne_zero)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (extended_degree_bound (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : mean_log_abs_norm R.φ ≤ iterate_F_R (Algebra.norm ℤ (solution_vector R finite_index_full_lattice.teichmuller_product)) := by rw [h_energy_eq_phi]; exact log_abs_le _
    rw [nonzero_weight_existence_main_implication_chains_2]; linarith
  ·
    have h1 : iterate_F_R (Algebra.norm ℤ (solution_vector R finite_index_full_lattice.teichmuller_product)) ≤ finrank ℚ F * log_house R.φ := by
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
      hB.multi_index_sub_add_single.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have block_count_with_ceil : log_house (∏ j, R.ub j ^ (ex r j - 1)) ≤ log_house (R.c - R.a) + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F :=
      hB.pointwise_subset_of_family_eq.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gap_expression : log_house (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) ≤ log_house R.c + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have h_degree_discr_eq : (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F =
        100 * ((dim_bound_b_combined (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F)) +
        100 * ((r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F) := by rw [hcF]; ring
    have hLE : discr_log_bound_height_bound_monomial_system F ≤ (dim_bound_b_combined (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_left l_pos fourier_parity
    have Q : log_house (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) + log_house (∏ j, R.ub j ^ (ex r j - 1)) +
        log_house (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) ≤ 10 * diophantine_approximation_height_bounds.ht X := by
      have := hB.b_prime_anticommutes_with_a; have := hB.local_pairing_log; have := hB.span_2
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end bounded_height_framework_2.F
