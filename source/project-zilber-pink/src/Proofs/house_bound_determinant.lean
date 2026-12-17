module
public import Proofs.energy_function_bounds
public import Proofs.matrix_map_height_identities
public import Proofs.trace_house_bound
public import Proofs.resultant_ring_map
public import Proofs.step_infimum_distance_metric
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace house_bound_determinant

variable {L : Type} [Field L] [NumberField L]

theorem house_zero_is_zero_product_log_bounds : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem house_bound_linear_factor (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have h_alg_indep_apply : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have uniform_height_bound_for_large_k : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) h_alg_indep_apply)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) h_alg_indep_apply)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem house_bound_power_linear_factor (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := house_bound_linear_factor (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem house_bound_linear_factor_product {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have hasFDeriv_re_of_hasDerivAt : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [hasFDeriv_re_of_hasDerivAt]
    have := house_bound_power_linear_factor (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def matrix_determinant_polynomial_house_bound_determinant {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, matrix_step_filtration_foundations.matrix_row_to_poly (parameterized_level_map v) 0 ^ (2 * R v)

theorem house_bound_determinant_polynomial {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((matrix_determinant_polynomial_house_bound_determinant parameterized_level_map R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [house_zero_is_zero_product_log_bounds]
  have := house_bound_linear_factor_product (fun v => parameterized_level_map v 0 0) (fun v => parameterized_level_map v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [matrix_determinant_polynomial_house_bound_determinant, matrix_step_filtration_foundations.matrix_row_to_poly] using this

theorem house_bound_determinant_coefficient {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_determinant_polynomial_house_bound_determinant parameterized_level_map R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, coeff_mul_X_pow']
  split_ifs
  · exact house_bound_determinant_polynomial parameterized_level_map R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [house_zero_is_zero_product_log_bounds] using this

end house_bound_determinant

namespace house_bound_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem elementwise_coloring_property {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) : h.W.sub_module_closure_inductive (E.atom_collection e) := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.atom_collection
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem pairwise_coloring_property {k : ℕ} (E : h.matrix_family_structure k) (e e' : ℕ) : h.W.sub_module_closure_inductive (E.shifted_supremum_submodule e e') := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.shifted_supremum_submodule
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _) (fun _ h1 _ h2 => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup h1 h2) ?_
  intro i _
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (elementwise_coloring_property h E e)

theorem coefficient_extraction_commutes {k : ℕ} (E : h.matrix_family_structure k) (e e' : ℕ) :
    matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations E.product_degree_multiplicative e e' = toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_determinant_polynomial_house_bound_determinant E.parameterized_level_map E.R) e e') := by
  show _ = (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_determinant_polynomial_house_bound_determinant E.parameterized_level_map E.R) e e').map (algebraMap (𝓞 L) L)
  rw [matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  congr 1
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.product_degree_multiplicative, matrix_determinant_polynomial_house_bound_determinant, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [matrix_step_filtration_foundations.matrix_row_to_poly, toF, Matrix.map_apply]

end house_bound_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

open house_bound_determinant in
theorem energy_decrease_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.is_real_vector →
    -h.normalized_degree (E.full_convolution_bound e e) ≤ -h.normalized_degree (E.shifted_supremum_submodule e (e + 2 * E.is_real_vector)) + scaled_energy_function h c E 1 := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hreg⟩ := trace_house_bound.matrix_to_vector_house_bound h
  have leading_coeff_nonzero : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  have h_log_d_le_e : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 e2_intertwining
  have hF : E.full_convolution_bound e e =
      (E.shifted_supremum_submodule e (e + 2 * E.is_real_vector)).preimage_2 (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_determinant_polynomial_house_bound_determinant E.parameterized_level_map E.R) e (e + 2 * E.is_real_vector))) := by
    rw [← coefficient_extraction_commutes h E]
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.full_convolution_bound, min_eq_left (by omega : e ≤ 2 * E.is_real_vector + 1)]
  have one_le_h : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have total_rank_sum_def : E.is_real_vector = ∑ v, E.R v := rfl
  have h_coeff_bound_2 : ∀ i j, NumberField.house
      (((matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_determinant_polynomial_house_bound_determinant E.parameterized_level_map E.R) e (e + 2 * E.is_real_vector)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector) := by
    intro i j
    have := house_bound_determinant_coefficient E.parameterized_level_map E.R one_le_h (fun v a b => E.bound v a b) e _ i j
    rwa [← total_rank_sum_def] at this
  have one_le_dim_2 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector) := by nlinarith
  have key := h.toExt.height_image_matrix_lower_bound (E.shifted_supremum_submodule e (e + 2 * E.is_real_vector)) (pairwise_coloring_property h E e _)
    (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_determinant_polynomial_house_bound_determinant E.parameterized_level_map E.R) e (e + 2 * E.is_real_vector)) hN (hreg _ _ h_coeff_bound_2)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.is_real_vector : ℝ)) * Real.log (supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector)) +
      3 * entropy_bound_m (e + 2 * (e + 2 * E.is_real_vector)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.is_real_vector : ℝ))) * Real.log (Fintype.card h.D) ≤
      scaled_energy_function h (4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have valuation_compat_2 : 0 ≤ 4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast (by omega : 1 ≤ E.is_real_vector)
    have one_lt_e : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have valuation_witness : (e : ℝ) ≤ 2 * E.is_real_vector := by exact_mod_cast e2_intertwining
    set x : ℝ := (E.is_real_vector : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have height_bound_11 : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have h_one_le_l : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) height_bound_11
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have log_nonneg_7 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have h_log_nonneg_16 : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have log_bound_8 : Real.log (supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector)) =
        Real.log supported_by_K_only + 2 * (E.is_real_vector : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.is_real_vector) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.is_real_vector) ≤ 10 * x := by linarith
    have filter_eval_clear_denominator : entropy_bound_m (e + 2 * (e + 2 * E.is_real_vector)) ≤ 10 * x * (5 * ℓ) := by
      unfold entropy_bound_m
      push_cast
      have nonvanishing_log_representation : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.is_real_vector))) ≤ 5 * ℓ := by
        have h_log_eq_2 : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [h_log_eq_2]
        apply Real.log_le_log (by linarith)
        have h_derived_series_le : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) height_bound_11 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_derived_series_le (by linarith)
        nlinarith
      have h_log_nonneg_29 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.is_real_vector))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 nonvanishing_log_representation h_log_nonneg_29 (by linarith)
    have sq_lower_bound : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left sq_lower_bound (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have h_theta_2 : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.is_real_vector : ℝ) ≤ 4 * x := by linarith
    have h_poly_coeff_nonneg : 0 ≤ (e : ℝ) + 2 * (E.is_real_vector : ℝ) := by linarith
    have h_log_coefficient_bound : ((e : ℝ) + 2 * (E.is_real_vector : ℝ)) * Real.log supported_by_K_only ≤ 4 * Real.log supported_by_K_only * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA leading_coeff_nonzero
      have := mul_le_mul_of_nonneg_left hP1 leading_coeff_nonzero
      linarith
    have h_log_bound_52 : ((e : ℝ) + 2 * (E.is_real_vector : ℝ)) * (2 * (E.is_real_vector : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.is_real_vector : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) h_log_nonneg_16 log_nonneg_7 (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) log_nonneg_7) (by linarith)
      linarith
    have sum_bounded_by_next_growth : 3 * entropy_bound_m (e + 2 * (e + 2 * E.is_real_vector)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have opaque_implication_3 : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.is_real_vector : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 h_log_d_le_e
      have := mul_le_mul_of_nonneg_left hP1 h_log_d_le_e
      linarith
    have hS := vertex_sum_nonneg h E
    have h_sum_log_bound : scaled_energy_function h (4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.conductor_sum (E.z v)) +
          (4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [scaled_energy_function, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log supported_by_K_only + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.conductor_sum (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [log_bound_8, mul_add, h_sum_log_bound]
    linarith
  linarith

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
