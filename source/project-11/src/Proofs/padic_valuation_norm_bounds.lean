import Proofs.number_field_weil_height
import Proofs.valuation_height_bounds_2
import Proofs.stage_threshold_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open _root_.NumberField Module
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

private theorem log_bound_implies_val_bound {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    bounded_height_framework.negation_vector n ≤ B :=
  (abs_log_eq_log_abs n hn).trans_le h

private theorem val_submultiplicative_five_factors (a b c e f : ℤ) :
    bounded_height_framework.negation_vector (a * b * c * e * f) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b + bounded_height_framework.negation_vector c + bounded_height_framework.negation_vector e + bounded_height_framework.negation_vector f := by
  linarith [abs_val_submultiplicative (a * b * c * e) f, abs_val_submultiplicative (a * b * c) e, abs_val_submultiplicative (a * b)
      c,
    abs_val_submultiplicative a b]

private theorem nonvanishing_product_power_minus_one {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem main_norm_inequality_chain {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : number_field_structure_weil_height_bounds F r) (hR : R.weak_weight_structure X)
    (sieve_nonzero_cond : δ * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤ diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X)
    (h_det_norm_lower_bound : (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X) :
    evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.c ≠ 0 ∧ evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.m ≠ 0 ∧
      finrank ℚ F * (diophantine_approximation_height_bounds.ht X - cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ≤
        bounded_height_framework.negation_vector (Algebra.norm ℤ (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.c)) ∧
      finrank ℚ F * (bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) + bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R
          bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three) + diophantine_approximation_height_bounds.ht X * (δ - 6 / r) -
          cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ (evaluation_vector_weil_height_bounds R
              bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1)) ∧
      bounded_height_framework.negation_vector (Algebra.norm ℤ (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1)) ≤ 10 * finrank ℚ F * diophantine_approximation_height_bounds.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, quadratic_form_bound_by_rank, h_continuous_bound⟩ := R.hn
  have hL : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_inv_in_w : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have inv_r_nonneg : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have h_r_le_r_pow4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have h_poly_expr : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (cubic_bound_constant (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [cubic_bound_constant]
  have hC : (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) =
      100 * ((cubic_bound_constant (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [cubic_bound_constant_scaled]
  have scaled_discr_bound_2 : (r : ℝ) * (finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_right h_r_le_r_pow4 (by positivity)
  have h_pow_four_bound : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right
      (by positivity) hL
  have tower_degree_lower_bound : (finrank ℚ F : ℝ) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right
      (by positivity) hL
  have nonneg_product_4 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by positivity
  have h_r_in_l : (r : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
      mul_le_mul_of_nonneg_right h_r_le_r_pow4 (by positivity)
  have h_degree_bound_23 : 100 * ((finrank ℚ F : ℝ) + 1) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ cubic_bound_constant (finrank ℚ F) *
      bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have orbit_separation : (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F = 100 * (cubic_bound_constant (finrank ℚ
      F) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)) + 100 * ((r : ℝ) ^ 4 *
          bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
    rw [hC]; ring
  have hM₁ : R.def_product_int ≠ 0 := by
    simp only [number_field_structure_weil_height_bounds.def_product_int]; positivity
  have hμ : (R.loc_scale : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero h_continuous_bound hM₁)
  have h_scale_nonzero : (R.loc_scale : 𝓞 F) * R.def_product_int ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.c = (R.loc_scale : 𝓞 F) * R.def_product_int * R.c := rfl
  have complex_norm_bound : evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two =
      ((R.loc_scale * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have idempotent_commutes_with_a : (R.le_add_dup : 𝓞 F) * R.a = R.def_prod_product_constructions_2 * R.a₂ := R.idempotent_commutes_with_a
    change (R.loc_scale : 𝓞 F) * R.def_prod_product_constructions_2 * R.def_zeta_product_a2 = _
    simp only [number_field_structure_weil_height_bounds.def_zeta_product_a2]; push_cast
    linear_combination (-((R.loc_scale : 𝓞 F) * R.ζ ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E)) * idempotent_commutes_with_a
  have map_to_V : evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three =
      ((R.loc_scale * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have matrix_dim : (R.nb : 𝓞 F) * (R.c - R.a) = R.def_prod_ub * R.b₂ := R.matrix_dim
    change (R.loc_scale : 𝓞 F) * R.def_prod_ub * R.def_xi_product_b2 = _
    simp only [number_field_structure_weil_height_bounds.def_xi_product_b2]; push_cast
    linear_combination (-((R.loc_scale : 𝓞 F) * R.ξ ^ r * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E)) * matrix_dim
  have negation_vector_bound_3 : bounded_height_framework.negation_vector R.M₀ ≤ ((finrank ℚ F : ℝ) + cubic_bound_constant (finrank ℚ F)) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
      F :=
    log_bound_implies_val_bound h_continuous_bound (by linarith [hR.log_m0_bound, hR.gcd])
  have h_negation_bound_3 := log_bound_implies_val_bound hsa hR.aux_bound.1
  have lsb := log_bound_implies_val_bound quadratic_form_bound_by_rank hR.aux_bound_height_house.1
  have neg_bound := log_bound_implies_val_bound hna hR.property_B_monotone_in_R.1
  have negation_vector_le := log_bound_implies_val_bound hnb hR.eval_sum_poly.1
  have negation_vector_bound := log_bound_implies_val_bound hnc hR.sc.1
  have additive_valuation_geometric_conditions := mul_le_mul_of_nonneg_left h_negation_bound_3 (Nat.cast_nonneg r)
  have scaled_discr_bound := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have neg_vec_mul_le_add : bounded_height_framework.negation_vector R.loc_scale ≤
      bounded_height_framework.negation_vector R.M₀ + bounded_height_framework.negation_vector (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E) :=
    abs_val_submultiplicative _ _
  have h_submult_five := val_submultiplicative_five_factors (R.property_B_monotone_in_R ^ r) (R.eval_sum_poly ^ r) R.le_add_dup R.nb R.implies_E
  have h_pow_le_mul := p_adic_val_pow_le_mul R.property_B_monotone_in_R r
  have p_adic_pow_le := p_adic_val_pow_le_mul R.eval_sum_poly r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + cubic_bound_constant (finrank ℚ F)) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
      F +
      3 * r * finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  have unitary_condition : bounded_height_framework.negation_vector (R.loc_scale * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E) ≤ K := by
    have := val_submultiplicative_five_factors R.loc_scale (R.eval_sum_poly ^ r) R.le_add_dup R.nb R.implies_E
    linarith
  have algebraic_closure_zmod_p_probabilistic_independence_bounds_2 : bounded_height_framework.negation_vector (R.loc_scale * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E) ≤ K := by
    have := val_submultiplicative_five_factors R.loc_scale (R.property_B_monotone_in_R ^ r) R.le_add_dup R.nb R.implies_E
    linarith
  have ha₀ : bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) ≤ K + bounded_height_framework.height_bound_monomial_system.log_house (R.a * R.ζ ^ r) := by
    rw [complex_norm_bound]; linarith [log_house_mul_le ((R.loc_scale * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), height_int_coe (F := F) (R.loc_scale * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E)]
  have hb₀ : bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three) ≤ K + bounded_height_framework.height_bound_monomial_system.log_house ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [map_to_V]; linarith [log_house_mul_le ((R.loc_scale * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), height_int_coe (F := F) (R.loc_scale * R.property_B_monotone_in_R ^ r * R.le_add_dup * R.nb * R.implies_E)]
  have moller_character_formula : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have norm_sup : (finrank ℚ F : ℝ) * bounded_height_framework.height_bound_monomial_system.log_house (R.a * R.ζ ^ r) ≤ log_abs_norm_weil_height_bounds R.a + finrank ℚ F * (r *
      bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hR.aux_bound.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ moller_character_formula] at this
  have exponential_growth_bounds_3 : (finrank ℚ F : ℝ) * bounded_height_framework.height_bound_monomial_system.log_house ((R.c - R.a) * R.ξ ^ r) ≤
      log_abs_norm_weil_height_bounds (R.c - R.a) + finrank ℚ F * (r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
    have := mul_le_mul_of_nonneg_left hR.aux_bound_height_house.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ moller_character_formula] at this
  have twisted_action_on_triple : log_abs_norm_weil_height_bounds R.a ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F +
      1)) :=
    (weil_height_bounds _ hR.ha).2.trans (by gcongr; exact hR.mul_e2_eq_self)
  have ub : log_abs_norm_weil_height_bounds (R.c - R.a) ≤
      finrank ℚ F * (diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1) + 1) :=
    (weil_height_bounds _ hR.hb).2.trans (by gcongr; exact hR.tower_function_growth_tower_construction)
  have nonunit_shift_preserves_nonunit : log_abs_norm_weil_height_bounds R.c ≤ finrank ℚ F * (diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) :=
    (weil_height_bounds _ R.hc).2.trans (by gcongr; exact hR.span_2)
  have hU : R.def_prod_product_constructions_2 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [number_field_structure_weil_height_bounds.def_prod_product_constructions_2, ← R.idempotent_commutes_with_a]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.def_prod_ub ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [number_field_structure_weil_height_bounds.def_prod_ub, ← R.matrix_dim]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.def_prod_product_constructions_3 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [number_field_structure_weil_height_bounds.def_prod_product_constructions_3, ← R.e_map_i_idempotent]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := nonvanishing_product_power_minus_one hU
  have hgb := nonvanishing_product_power_minus_one hV
  have alg_elem_in_bot_over_alg_closed := nonvanishing_product_power_minus_one hW
  have hφ : log_abs_norm_weil_height_bounds R.def_triple_product_minus_one = log_abs_norm_weil_height_bounds (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) +
      log_abs_norm_weil_height_bounds (∏ j, R.ub j ^ (ex r j - 1)) + log_abs_norm_weil_height_bounds (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) := by
    rw [number_field_structure_weil_height_bounds.def_triple_product_minus_one, weil_height_mul _ _ (mul_ne_zero hga hgb) alg_elem_in_bot_over_alg_closed,
      weil_height_mul _ _ hga hgb]
  have hψ : evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 = R.def_triple_product_minus_one := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero h_scale_nonzero R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := log_abs_le_height (Algebra.norm ℤ (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.c))
    change log_abs_norm_weil_height_bounds _ ≤ _ at h1
    rw [zc, weil_height_mul _ _ h_scale_nonzero R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
        by linarith
    linarith [(weil_height_bounds _ h_scale_nonzero).1, hR.implies_E, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := log_abs_le_height (Algebra.norm ℤ (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1))
    change log_abs_norm_weil_height_bounds _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have sc_from_ack_two := hR.property_B_monotone_in_R.2.2
    have filter_bilinear_form_step := hR.eval_sum_poly.2.2
    have gaussian_sum := hR.sc.2.2
    rw [div_eq_mul_inv] at sc_from_ack_two filter_bilinear_form_step gaussian_sum ⊢
    generalize (r : ℝ)⁻¹ = t at sc_from_ack_two filter_bilinear_form_step gaussian_sum h_inv_in_w inv_r_nonneg ⊢
    have delta_bound_hypothesis := hR.max_distance
    have implies_e := hR.implies_E
    have h_mul_le_4 := mul_le_mul_of_nonneg_left sieve_nonzero_cond (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have lie_algebra_matrix_realization := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have integrally_bounded := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left twisted_action_on_triple inv_r_nonneg
    have tb := mul_le_mul_of_nonneg_left ub inv_r_nonneg
    have matrix_product_identity_implication := mul_le_mul_of_nonneg_left nonunit_shift_preserves_nonunit inv_r_nonneg
    obtain ⟨continuous_derivation_structure, intro_hypothesis_6⟩ : ∃ continuous_derivation_structure : ℝ, continuous_derivation_structure = 2 * K + 2 * r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + 10 * finrank ℚ F +
        6 +
        t * (6 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) + 3 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) + bounded_height_framework.height_bound_monomial_system.log_house
        (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three)) +
        finrank ℚ F * (δ * diophantine_approximation_height_bounds.ht X) - 6 * t * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) -
        finrank ℚ F * continuous_derivation_structure ≤ log_abs_norm_weil_height_bounds R.def_triple_product_minus_one := by
      rw [intro_hypothesis_6]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 h_inv_in_w) (by positivity)
    have rank_discr_bound : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
      le_mul_of_one_le_right (by positivity) hL
    have h_applied_5 : continuous_derivation_structure ≤ cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
      rw [intro_hypothesis_6, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left h_applied_5 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : bounded_height_framework.negation_vector (Algebra.norm ℤ (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1)) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house
        R.def_triple_product_minus_one :=
      abs_norm_bounded_by_house_times_degree _
    have h2 : bounded_height_framework.height_bound_monomial_system.log_house R.def_triple_product_minus_one ≤ bounded_height_framework.height_bound_monomial_system.log_house (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) +
        bounded_height_framework.height_bound_monomial_system.log_house (∏ j, R.ub j ^ (ex r j - 1)) + bounded_height_framework.height_bound_monomial_system.log_house (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)) := by
      rw [number_field_structure_weil_height_bounds.def_triple_product_minus_one]
      linarith [log_house_mul_le ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)), log_house_mul_le (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have bound_q_P := hR.property_B_monotone_in_R.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have block_count_with_ceil := hR.eval_sum_poly.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have gap_expression := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : bounded_height_framework.height_bound_monomial_system.log_house R.def_triple_product_minus_one ≤ 10 * diophantine_approximation_height_bounds.ht X := by
      linarith [hR.mul_e2_eq_self, hR.tower_function_growth_tower_construction, hR.span_2]
    calc _ ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house R.def_triple_product_minus_one := h1
      _ ≤ finrank ℚ F * (10 * diophantine_approximation_height_bounds.ht X) := by gcongr
      _ = _ := by ring

end multivariate_polynomial_homogeneous.weil_height_bounds_2
