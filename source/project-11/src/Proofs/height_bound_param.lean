import Proofs.number_field_weil_height
import Proofs.valuation_height_bounds_2
import Proofs.stage_threshold_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField Module
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

variable {F : Type} [Field F] [NumberField F]

private def decaying_lambda (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((cubic_bound_constant (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F

private theorem param_scaling_identity (r : ℕ) :
    (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F = 100 * decaying_lambda F r := by
  have h : (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) =
      100 * ((cubic_bound_constant (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [cubic_bound_constant_scaled]
    push_cast
    ring
  rw [decaying_lambda, h, mul_assoc]

private theorem number_field_degree_at_least_one : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem param_dominates_products {r : ℕ} (hr : 2 ≤ r) :
    bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r ∧ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r ∧
      r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r ∧
      r * finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r ∧
      (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r ∧
      cubic_bound_constant (finrank ℚ F) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_r_le_r_pow4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_r_le_r_pow4 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans h_r_le_r_pow4)
  have key : ∀ c : ℝ, c ≤ (cubic_bound_constant (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ decaying_lambda F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F])
  have h_convex_comb_2 := key 1 (by linarith)
  rw [one_mul] at h_convex_comb_2
  refine ⟨h_convex_comb_2, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem exponent_at_least_one_weil_height_bounds {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem log_height_integer_mul_bound (n : ℤ) (y : 𝓞 F) :
    bounded_height_framework.height_bound_monomial_system.log_house ((n : 𝓞 F) * y) ≤ bounded_height_framework.negation_vector n + bounded_height_framework.height_bound_monomial_system.log_house y := by
  have := log_house_mul_le (n : 𝓞 F) y
  rwa [height_int_coe] at this

private theorem product_log_height_bound_weil_height_bounds {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : good_tuple_condition_weil_height_bounds r u n y) :
    bounded_height_framework.height_bound_monomial_system.log_house (∏ j, u j ^ ex r j) ≤ bounded_height_framework.height_bound_monomial_system.log_house y + (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      bounded_height_framework.height_bound_monomial_system.log_house (∏ j, u j ^ (ex r j - 1)) ≤ bounded_height_framework.height_bound_monomial_system.log_house y + (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      ∀ j, bounded_height_framework.height_bound_monomial_system.log_house (u j) ≤ bounded_height_framework.height_bound_monomial_system.log_house y + (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using exponent_at_least_one_weil_height_bounds hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem scaled_element_log_height_bound {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : auxiliary_bound_condition_weil_height_bounds r ζ α s y) (hy : y ≠ 0) :
    bounded_height_framework.height_bound_monomial_system.log_house (y * ζ ^ r) ≤ bounded_height_framework.height_bound_monomial_system.log_house y + r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have : log_abs_norm_weil_height_bounds y / finrank ℚ F ≤ bounded_height_framework.height_bound_monomial_system.log_house y := by
    rw [div_le_iff₀ (by linarith [number_field_degree_at_least_one (F := F)]), mul_comm]
    exact (weil_height_bounds y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section valuation_exponent_bounds

variable {r : ℕ} {X : F} {R : number_field_structure_weil_height_bounds F r}

private theorem coefficients_log_height_bound (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house R.a ≤ diophantine_approximation_height_bounds.ht X + 6 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (R.c - R.a) ≤ diophantine_approximation_height_bounds.ht X + 6 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house R.c ≤ diophantine_approximation_height_bounds.ht X + 6 * decaying_lambda F r := by
  obtain ⟨h_convex_comb_2, finrank_le_t, -⟩ := param_dominates_products (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
    le_mul_of_one_le_right (by positivity) (discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F)
  have := discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F
  exact ⟨by linarith [hR.mul_e2_eq_self], by linarith [hR.tower_function_growth_tower_construction], by linarith [hR.span_2]⟩

private theorem integer_heights_bounded_by_param (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.negation_vector (R.property_B_monotone_in_R ^ r) ≤ decaying_lambda F r ∧ bounded_height_framework.negation_vector (R.eval_sum_poly ^ r) ≤ decaying_lambda F r ∧
      bounded_height_framework.negation_vector R.le_add_dup ≤ decaying_lambda F r ∧ bounded_height_framework.negation_vector R.nb ≤ decaying_lambda F r ∧
      bounded_height_framework.negation_vector R.implies_E ≤ decaying_lambda F r ∧ bounded_height_framework.negation_vector R.M₀ ≤ 2 * decaying_lambda F r := by
  obtain ⟨-, finrank_le_t, -, h_degree_bound_3, rank_bound, -, h_dominates_prod⟩ := param_dominates_products (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, quadratic_form_bound_by_rank, h_continuous_bound⟩ := R.hn
  have house_pow_le_pow_house (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) :
      bounded_height_framework.negation_vector (s ^ r) ≤ decaying_lambda F r := by
    have := p_adic_val_pow_le_mul s r
    rw [abs_log_eq_log_abs _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) :
      bounded_height_framework.negation_vector s ≤ decaying_lambda F r := by
    rw [abs_log_eq_log_abs _ hs]
    linarith
  refine ⟨house_pow_le_pow_house _ hsa hR.aux_bound.1, house_pow_le_pow_house _ quadratic_form_bound_by_rank hR.aux_bound_height_house.1, hint _ hna hR.property_B_monotone_in_R.1, hint _ hnb hR.eval_sum_poly.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [abs_log_eq_log_abs _ h_continuous_bound]
  linarith [hR.log_m0_bound, hR.gcd]

private theorem more_integer_height_bounds (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.negation_vector R.def_product_int ≤ 5 * decaying_lambda F r ∧ bounded_height_framework.negation_vector R.loc_scale ≤ 7 * decaying_lambda F r := by
  obtain ⟨h_negation_bound_2, h_neg_vec_bound_2, h_leq_t, h_negation_bound, h_le_sum, heights_bounded⟩ := integer_heights_bounded_by_param hr hR
  have h : bounded_height_framework.negation_vector R.def_product_int ≤ 5 * decaying_lambda F r := by
    unfold number_field_structure_weil_height_bounds.def_product_int
    linarith [abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup * R.nb) R.implies_E,
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup) R.nb, abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r) R.le_add_dup,
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r) (R.eval_sum_poly ^ r)]
  refine ⟨h, ?_⟩
  unfold number_field_structure_weil_height_bounds.loc_scale
  linarith [abs_val_submultiplicative R.M₀ R.def_product_int]

private theorem transformed_element_log_height_bound (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience) ≤ diophantine_approximation_height_bounds.ht X / r + 4 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ≤ diophantine_approximation_height_bounds.ht X / r + 4 * decaying_lambda F r := by
  obtain ⟨hla, hlb, -⟩ := coefficients_log_height_bound hr hR
  obtain ⟨h_convex_comb_2, finrank_le_t, -⟩ := param_dominates_products (F := F) hr
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ decaying_lambda F r := by linarith [discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]
  have log_height_division_bound (y : 𝓞 F) (hy : bounded_height_framework.height_bound_monomial_system.log_house y ≤ diophantine_approximation_height_bounds.ht X + 6 * decaying_lambda F r) :
      bounded_height_framework.height_bound_monomial_system.log_house y / r ≤ diophantine_approximation_height_bounds.ht X / r + 3 * decaying_lambda F r := by
    have h2 : 6 * decaying_lambda F r / r ≤ 3 * decaying_lambda F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left norm_inv_two_real_le_one hT]
    calc bounded_height_framework.height_bound_monomial_system.log_house y / r ≤ (diophantine_approximation_height_bounds.ht X + 6 * decaying_lambda F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = diophantine_approximation_height_bounds.ht X / r + 6 * decaying_lambda F r / r := add_div _ _ _
      _ ≤ diophantine_approximation_height_bounds.ht X / r + 3 * decaying_lambda F r := add_le_add_right h2 _
  constructor
  · calc bounded_height_framework.height_bound_monomial_system.log_house R.α ≤ bounded_height_framework.height_bound_monomial_system.log_house R.a / r + finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := hR.aux_bound.2.2
      _ ≤ diophantine_approximation_height_bounds.ht X / r + 3 * decaying_lambda F r + decaying_lambda F r := add_le_add (log_height_division_bound _ hla) finrank_le_t
      _ = diophantine_approximation_height_bounds.ht X / r + 4 * decaying_lambda F r := by ring
  · calc bounded_height_framework.height_bound_monomial_system.log_house R.β ≤ bounded_height_framework.height_bound_monomial_system.log_house (R.c - R.a) / r + finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := hR.aux_bound_height_house.2.2
      _ ≤ diophantine_approximation_height_bounds.ht X / r + 3 * decaying_lambda F r + decaying_lambda F r := add_le_add (log_height_division_bound _ hlb) finrank_le_t
      _ = diophantine_approximation_height_bounds.ht X / r + 4 * decaying_lambda F r := by ring

private theorem bound_scaled_powers (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house (R.a * R.ζ ^ r) ≤ diophantine_approximation_height_bounds.ht X + 7 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house ((R.c - R.a) * R.ξ ^ r) ≤ diophantine_approximation_height_bounds.ht X + 7 * decaying_lambda F r := by
  obtain ⟨hla, hlb, -⟩ := coefficients_log_height_bound hr hR
  obtain ⟨-, -, trace_linear_map_def, -⟩ := param_dominates_products (F := F) hr
  exact ⟨by linarith [scaled_element_log_height_bound hR.aux_bound hR.ha],
    by linarith [scaled_element_log_height_bound hR.aux_bound_height_house hR.hb]⟩

private theorem bound_substituted_pair (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) ≤ diophantine_approximation_height_bounds.ht X + 18 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three) ≤ diophantine_approximation_height_bounds.ht X + 18 * decaying_lambda F r := by
  obtain ⟨h_negation_bound_2, h_neg_vec_bound_2, h_leq_t, h_negation_bound, h_le_sum, -⟩ := integer_heights_bounded_by_param hr hR
  obtain ⟨-, h_neg_vec_bound_3⟩ := more_integer_height_bounds hr hR
  obtain ⟨scaled_powers_bound, h_kahler_eq⟩ := bound_scaled_powers hr hR
  constructor
  · have e : evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two =
        ((R.loc_scale * (R.eval_sum_poly ^ r * R.nb * R.implies_E * R.le_add_dup) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.loc_scale : 𝓞 F) * R.def_prod_product_constructions_2 * R.def_zeta_product_a2 = _
      unfold number_field_structure_weil_height_bounds.def_zeta_product_a2 number_field_structure_weil_height_bounds.def_prod_product_constructions_2
      push_cast
      linear_combination (-((R.loc_scale : 𝓞 F) * R.ζ ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E)) * R.idempotent_commutes_with_a
    rw [e]
    linarith [log_height_integer_mul_bound (R.loc_scale * (R.eval_sum_poly ^ r * R.nb * R.implies_E * R.le_add_dup)) (R.a * R.ζ ^ r),
      abs_val_submultiplicative R.loc_scale (R.eval_sum_poly ^ r * R.nb * R.implies_E * R.le_add_dup),
      abs_val_submultiplicative (R.eval_sum_poly ^ r * R.nb * R.implies_E) R.le_add_dup,
      abs_val_submultiplicative (R.eval_sum_poly ^ r * R.nb) R.implies_E, abs_val_submultiplicative (R.eval_sum_poly ^ r) R.nb]
  · have e : evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three =
        ((R.loc_scale * (R.property_B_monotone_in_R ^ r * R.le_add_dup * R.implies_E * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.loc_scale : 𝓞 F) * R.def_prod_ub * R.def_xi_product_b2 = _
      unfold number_field_structure_weil_height_bounds.def_xi_product_b2 number_field_structure_weil_height_bounds.def_prod_ub
      push_cast
      linear_combination (-((R.loc_scale : 𝓞 F) * R.ξ ^ r * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E)) * R.matrix_dim
    rw [e]
    linarith [log_height_integer_mul_bound (R.loc_scale * (R.property_B_monotone_in_R ^ r * R.le_add_dup * R.implies_E * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      abs_val_submultiplicative R.loc_scale (R.property_B_monotone_in_R ^ r * R.le_add_dup * R.implies_E * R.nb),
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.le_add_dup * R.implies_E) R.nb,
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.le_add_dup) R.implies_E, abs_val_submultiplicative (R.property_B_monotone_in_R ^ r) R.le_add_dup]

private theorem bound_substituted_triple_and_m (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.a) ≤ diophantine_approximation_height_bounds.ht X + 18 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.b) ≤ diophantine_approximation_height_bounds.ht X + 18 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.c) ≤ diophantine_approximation_height_bounds.ht X + 18 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.m) ≤ 14 * decaying_lambda F r := by
  obtain ⟨hla, hlb, hlc⟩ := coefficients_log_height_bound hr hR
  obtain ⟨h_kernel, h_neg_vec_bound_3⟩ := more_integer_height_bounds hr hR
  have h (y : 𝓞 F) (hy : bounded_height_framework.height_bound_monomial_system.log_house y ≤ diophantine_approximation_height_bounds.ht X + 6 * decaying_lambda F r) :
      bounded_height_framework.height_bound_monomial_system.log_house ((R.loc_scale : 𝓞 F) * (R.def_product_int : 𝓞 F) * y) ≤
        diophantine_approximation_height_bounds.ht X + 18 * decaying_lambda F r := by
    rw [← Int.cast_mul]
    linarith [log_height_integer_mul_bound (R.loc_scale * R.def_product_int) y, abs_val_submultiplicative R.loc_scale R.def_product_int]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change bounded_height_framework.height_bound_monomial_system.log_house ((R.loc_scale : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, height_int_coe]
  have := p_adic_val_pow_le_mul R.loc_scale 2
  norm_num at this
  linarith

private theorem bound_field_elements (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house R.def_zeta_product_a2 ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X + 11 * (finrank ℚ F * decaying_lambda F r) ∧
      bounded_height_framework.height_bound_monomial_system.log_house R.def_xi_product_b2 ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X + 11 * (finrank ℚ F * decaying_lambda F r) ∧
      bounded_height_framework.height_bound_monomial_system.log_house R.def_product_c2 ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X + 12 * (finrank ℚ F * decaying_lambda F r) := by
  obtain ⟨h_convex_comb_2, -, -, -, -, h_r_pow_four_l, -⟩ := param_dominates_products (F := F) hr
  obtain ⟨h_negation_bound_2, h_neg_vec_bound_2, h_leq_t, h_negation_bound, h_le_sum, -⟩ := integer_heights_bounded_by_param hr hR
  obtain ⟨hla, hlb, hlc⟩ := coefficients_log_height_bound hr hR
  obtain ⟨scaled_powers_bound, h_kahler_eq⟩ := bound_scaled_powers hr hR
  obtain ⟨hU, -⟩ := product_log_height_bound_weil_height_bounds hr hR.property_B_monotone_in_R
  obtain ⟨hV, -⟩ := product_log_height_bound_weil_height_bounds hr hR.eval_sum_poly
  obtain ⟨hW, -⟩ := product_log_height_bound_weil_height_bounds hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := number_field_degree_at_least_one (F := F)
  have moller_column_decomposition : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have h_moller : decaying_lambda F r ≤ finrank ℚ F * decaying_lambda F r :=
    le_mul_of_one_le_left (by linarith [discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]) hd
  have h_bound_24 : ∏ j, R.twisted_action_on_triple j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.idempotent_commutes_with_a ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.matrix_dim ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have h_w_nonneg : ∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.e_map_i_idempotent ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : bounded_height_framework.height_bound_monomial_system.log_house (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * diophantine_approximation_height_bounds.ht X + 8 * (finrank ℚ F * decaying_lambda F r) := by
    have := valuation_quotient_bound_weil_height_bounds (R.ζ ^ r * R.a₂) _ h_bound_24
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.twisted_action_on_triple j ^ ex r j = (R.le_add_dup : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.idempotent_commutes_with_a] at this
    linarith [log_height_integer_mul_bound R.le_add_dup (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ diophantine_approximation_height_bounds.ht X + 7 * decaying_lambda F r)) moller_column_decomposition]
  have lb₂ : bounded_height_framework.height_bound_monomial_system.log_house (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * diophantine_approximation_height_bounds.ht X + 8 * (finrank ℚ F * decaying_lambda F r) := by
    have := valuation_quotient_bound_weil_height_bounds (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.matrix_dim] at this
    linarith [log_height_integer_mul_bound R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ diophantine_approximation_height_bounds.ht X + 7 * decaying_lambda F r)) moller_column_decomposition]
  have h_log_house_bound_10 : bounded_height_framework.height_bound_monomial_system.log_house R.c₂ ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X + 8 * (finrank ℚ F * decaying_lambda F r) := by
    have := valuation_quotient_bound_weil_height_bounds R.c₂ _ h_w_nonneg
    rw [show R.c₂ * ∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j = (R.implies_E : 𝓞 F) * R.c by rw [R.e_map_i_idempotent, mul_comm]] at this
    linarith [log_height_integer_mul_bound R.implies_E R.c, discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ diophantine_approximation_height_bounds.ht X + 7 * decaying_lambda F r)) moller_column_decomposition]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.def_zeta_product_a2 = ((R.eval_sum_poly ^ r * R.nb * R.implies_E : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold number_field_structure_weil_height_bounds.def_zeta_product_a2; push_cast; ring]
    linarith [log_height_integer_mul_bound (R.eval_sum_poly ^ r * R.nb * R.implies_E) (R.ζ ^ r * R.a₂),
      abs_val_submultiplicative (R.eval_sum_poly ^ r * R.nb) R.implies_E, abs_val_submultiplicative (R.eval_sum_poly ^ r) R.nb]
  · rw [show R.def_xi_product_b2 = ((R.property_B_monotone_in_R ^ r * R.le_add_dup * R.implies_E : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold number_field_structure_weil_height_bounds.def_xi_product_b2; push_cast; ring]
    linarith [log_height_integer_mul_bound (R.property_B_monotone_in_R ^ r * R.le_add_dup * R.implies_E) (R.ξ ^ r * R.b₂),
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.le_add_dup) R.implies_E, abs_val_submultiplicative (R.property_B_monotone_in_R ^ r) R.le_add_dup]
  · rw [show R.def_product_c2 = ((R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold number_field_structure_weil_height_bounds.def_product_c2; push_cast; ring]
    linarith [log_height_integer_mul_bound (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup * R.nb) R.c₂,
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup) R.nb, abs_val_submultiplicative (R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r) R.le_add_dup,
      abs_val_submultiplicative (R.property_B_monotone_in_R ^ r) (R.eval_sum_poly ^ r)]

private theorem bound_t0_and_s0_plus_t0 (hr : 2 ≤ r) (hR : R.weak_weight_structure X) :
    bounded_height_framework.height_bound_monomial_system.log_house R.t₀ ≤ 2 * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) + 11 * (finrank ℚ F * decaying_lambda F r) ∧
      bounded_height_framework.height_bound_monomial_system.log_house (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) + 12 * (finrank ℚ F * decaying_lambda F r) := by
  obtain ⟨h_convex_comb_2, finrank_le_t, -, -, -, -, h_dominates_prod⟩ := param_dominates_products (F := F) hr
  obtain ⟨-, -, -, -, -, heights_bounded⟩ := integer_heights_bounded_by_param hr hR
  obtain ⟨hla, -, hlc⟩ := coefficients_log_height_bound hr hR
  have hd := number_field_degree_at_least_one (F := F)
  have h_moller : decaying_lambda F r ≤ finrank ℚ F * decaying_lambda F r :=
    le_mul_of_one_le_left (by linarith [discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.span_2 (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (house_nonneg_multivariate_polynomial_homogeneous_2 R.c)
  have ls₀ : bounded_height_framework.height_bound_monomial_system.log_house R.s₀ ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X + 2 * (finrank ℚ F * decaying_lambda F r) := by
    linarith [hR.house_bound_2]
  have h_edge_lt_one : bounded_height_framework.height_bound_monomial_system.log_house R.t₀ ≤
      2 * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) + 11 * (finrank ℚ F * decaying_lambda F r) := by
    have := valuation_quotient_bound_weil_height_bounds R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at this
    have hsum := valuation_add_ultrametric (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [height_int_coe, valuation_neg_symmetric_weil_height_bounds] at hsum
    linarith [max_le_add_of_nonneg (log_abs_nonneg_multivariate_polynomial_homogeneous R.M₀) (house_nonneg_multivariate_polynomial_homogeneous_2 (R.s₀ * R.a)),
      log_house_mul_le R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]
  have hmax : max (bounded_height_framework.height_bound_monomial_system.log_house R.s₀) (bounded_height_framework.height_bound_monomial_system.log_house R.t₀) ≤
      2 * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) + 11 * (finrank ℚ F * decaying_lambda F r) :=
    max_le (by linarith [discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]) h_edge_lt_one
  exact ⟨h_edge_lt_one, by linarith [valuation_add_ultrametric R.s₀ R.t₀, discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]⟩

private theorem bound_substituted_large_height (hr : 2 ≤ r) (hR : R.weak_weight_structure X)
    (h_det_norm_lower_bound : 100 * decaying_lambda F r ≤ diophantine_approximation_height_bounds.ht X) (x : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R x) ≤ 10 * finrank ℚ F * diophantine_approximation_height_bounds.ht X := by
  obtain ⟨h_convex_comb_2, -, -, -, -, h_r_pow_four_l, -⟩ := param_dominates_products (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := coefficients_log_height_bound hr hR
  obtain ⟨h_col_index, bound_sub_pair⟩ := bound_substituted_pair hr hR
  obtain ⟨la, lb, lc, lm⟩ := bound_substituted_triple_and_m hr hR
  obtain ⟨la₁, lb₁, h_bound_field⟩ := bound_field_elements hr hR
  obtain ⟨h_edge_lt_one, scalar_multiple_constant_coefficient_adjustment⟩ := bound_t0_and_s0_plus_t0 hr hR
  obtain ⟨-, ga, twisted_action_on_triple⟩ := product_log_height_bound_weil_height_bounds hr hR.property_B_monotone_in_R
  obtain ⟨-, gb, ub⟩ := product_log_height_bound_weil_height_bounds hr hR.eval_sum_poly
  obtain ⟨-, gc, nonunit_shift_preserves_nonunit⟩ := product_log_height_bound_weil_height_bounds hr hR.sc
  have hd := number_field_degree_at_least_one (F := F)
  have hL := discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F
  have hT : 0 ≤ decaying_lambda F r := by linarith
  have hH : 0 ≤ diophantine_approximation_height_bounds.ht X := by linarith
  have h_moller : decaying_lambda F r ≤ finrank ℚ F * decaying_lambda F r := le_mul_of_one_le_left hT hd
  have d_le_h : diophantine_approximation_height_bounds.ht X ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X := le_mul_of_one_le_left hH hd
  have height_ineq : 100 * (finrank ℚ F * decaying_lambda F r) ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht X := by
    linarith [mul_le_mul_of_nonneg_left h_det_norm_lower_bound (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, h_left_inverse⟩ : bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience) ≤ diophantine_approximation_height_bounds.ht X + 4 * decaying_lambda F r ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ≤ diophantine_approximation_height_bounds.ht X + 4 * decaying_lambda F r := by
    have h_h_bound : diophantine_approximation_height_bounds.ht X / r ≤ diophantine_approximation_height_bounds.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, h_left_inverse⟩ := transformed_element_log_height_bound hr hR
    exact ⟨lα.trans (add_le_add_left h_h_bound _), h_left_inverse.trans (add_le_add_left h_h_bound _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact h_left_inverse.trans (by linarith)
    · exact h_col_index.trans (by linarith)
    · exact bound_sub_pair.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact h_edge_lt_one.trans (by linarith)
    · exact scalar_multiple_constant_coefficient_adjustment.trans (by linarith)
    · change bounded_height_framework.height_bound_monomial_system.log_house R.def_triple_product_minus_one ≤ _
      unfold number_field_structure_weil_height_bounds.def_triple_product_minus_one
      linarith [log_house_mul_le ((∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1)),
        log_house_mul_le (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change bounded_height_framework.height_bound_monomial_system.log_house (R.t₀ * R.def_xi_product_b2 * R.def_product_c2) ≤ _
      linarith [log_house_mul_le (R.t₀ * R.def_xi_product_b2) R.def_product_c2, log_house_mul_le R.t₀ R.def_xi_product_b2]
    · change bounded_height_framework.height_bound_monomial_system.log_house ((R.s₀ + R.t₀) * R.def_zeta_product_a2 * R.def_product_c2) ≤ _
      linarith [log_house_mul_le ((R.s₀ + R.t₀) * R.def_zeta_product_a2) R.def_product_c2,
        log_house_mul_le (R.s₀ + R.t₀) R.def_zeta_product_a2]
    · change bounded_height_framework.height_bound_monomial_system.log_house (R.t₀ * R.def_xi_product_b2 * R.def_zeta_product_a2 -
        (R.s₀ + R.t₀) * R.def_zeta_product_a2 * R.def_xi_product_b2) ≤ _
      have hsub := valuation_add_ultrametric (R.t₀ * R.def_xi_product_b2 * R.def_zeta_product_a2)
        (-((R.s₀ + R.t₀) * R.def_zeta_product_a2 * R.def_xi_product_b2))
      rw [valuation_neg_symmetric_weil_height_bounds, ← sub_eq_add_neg] at hsub
      have hmax : max (bounded_height_framework.height_bound_monomial_system.log_house (R.t₀ * R.def_xi_product_b2 * R.def_zeta_product_a2))
          (bounded_height_framework.height_bound_monomial_system.log_house ((R.s₀ + R.t₀) * R.def_zeta_product_a2 * R.def_xi_product_b2)) ≤
          4 * (finrank ℚ F * diophantine_approximation_height_bounds.ht X) + 34 * (finrank ℚ F * decaying_lambda F r) :=
        max_le
          (by linarith [log_house_mul_le (R.t₀ * R.def_xi_product_b2) R.def_zeta_product_a2, log_house_mul_le R.t₀ R.def_xi_product_b2])
          (by linarith [log_house_mul_le ((R.s₀ + R.t₀) * R.def_zeta_product_a2) R.def_xi_product_b2,
            log_house_mul_le (R.s₀ + R.t₀) R.def_zeta_product_a2])
      linarith
  · fin_cases v
    · exact (twisted_action_on_triple j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (nonunit_shift_preserves_nonunit j).trans (by linarith)

end valuation_exponent_bounds

theorem main_height_bound_bundle {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : number_field_structure_weil_height_bounds F r) (hR : R.weak_weight_structure X)
    (h_det_norm_lower_bound : (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X) :
    (∀ x, bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R x) ≤ 10 * finrank ℚ F * diophantine_approximation_height_bounds.ht X) ∧
      (∀ x ∈ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, bounded_height_framework.height_bound_monomial_system.index_type_convenience.b, bounded_height_framework.height_bound_monomial_system.index_type_convenience.c} :
          Set (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)),
        bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R x) ≤ diophantine_approximation_height_bounds.ht X + cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ∧
      (bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience) ≤
          diophantine_approximation_height_bounds.ht X / r + cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
        bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ≤
          diophantine_approximation_height_bounds.ht X / r + cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ∧
      bounded_height_framework.height_bound_monomial_system.log_house (evaluation_vector_weil_height_bounds R bounded_height_framework.height_bound_monomial_system.index_type_convenience.m) ≤ cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  rw [param_scaling_identity] at h_det_norm_lower_bound ⊢
  obtain ⟨h_col_index, bound_sub_pair⟩ := bound_substituted_pair hr hR
  obtain ⟨la, lb, lc, lm⟩ := bound_substituted_triple_and_m hr hR
  have hT : 0 ≤ decaying_lambda F r := by
    linarith [(param_dominates_products (F := F) hr).1, discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F]
  refine ⟨bound_substituted_large_height hr hR h_det_norm_lower_bound, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * decaying_lambda F r ≤ 100 * decaying_lambda F r := by linarith
    obtain ⟨lα, h_left_inverse⟩ := transformed_element_log_height_bound hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), h_left_inverse.trans (add_le_add_right h4 _)⟩

end multivariate_polynomial_homogeneous.weil_height_bounds_2
