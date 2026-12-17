module
public import Proofs.galois_field_data_construction
public import Proofs.binomial_approximation
public import Proofs.energy_quadratic_form_bounds
public import Proofs.matrix_family_finite_step
public import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field
namespace matrix_family_counting_bound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem onepoint_image_injective (k : ℕ) : Function.Injective fun v : Fin k => ((probabilistic_independence_bounds.symmetry_extension.negated_fin_embedding k v : ℤ) : L) := by
  intro a b h
  simp only [probabilistic_independence_bounds.symmetry_extension.negated_fin_embedding, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def construct_matrix_family_matrix_family_counting_bound (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.finite_step_range_condition (z v))
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) : w.matrix_family_structure k where
  tomatrix_step_function_data_structure := probabilistic_independence_bounds.symmetry_extension.construct_diagram_data (onepoint_image_injective k) z R hz
  parameterized_level_map v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [probabilistic_independence_bounds.symmetry_extension.construct_diagram_data, matrix_map_int_to_ring, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have boolean_component_weight : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using boolean_component_weight)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem matrix_eval_properties (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (E : w.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.finite_step_range_condition (E.box_sum_over_finite_set ((Q : L), 1)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set ((Q : L), 1)) E.is_real_vector ∧
      (E.box_sum_over_finite_set ((Q : L), 1)).step_mean = ∑ v, (E.z v).step_mean := by
  have hoff : E.bounded_prime_predicate ((Q : L), 1) := energy_lower_bounds_and_inequality_chains.holds_for_positive_Q w.tomasking_structure E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨energy_bounds_and_matrix_moves.field_element_property w.tomasking_structure E hoff, ?_, ?_⟩
  · rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hoff]; exact matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity _ hp0
  · rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hoff]; exact matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum _ hp0

theorem counting_upper_bound_matrix_family_counting_bound (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (E : w.matrix_family_structure k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (from_membership : 1 ≤ k)
    (h_q_plus_one_bound : 1 ≤ Q) (h_matrix_eq : (E.is_real_vector : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.conductor_sum (E.z v) = w.conductor_sum z)
    (h_fixed_point : w.conductor_sum z ≤ l * B') (b_nonneg : 0 ≤ l * B') (hc0 : 0 ≤ w.supported_by_K_only) :
    w.error_budget_field_ext_reduction_map w.supported_by_K_only E (Q + k) ≤ w.supported_by_K_only / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_q_plus_one_bound
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have log_nonneg_11 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h_k_le_d
  have h_log_nonneg_3 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold masking_structure.error_budget_field_ext_reduction_map
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h_matrix_eq, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have two_pow_k_bound : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have h_log_two_nonneg : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) two_pow_k_bound
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) h_log_two_nonneg
  have h_top_le_preimage : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have q_pow_nonzero_div : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have h_linear_map : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this q_pow_nonzero_div
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_orthogonal_7 : (k : ℝ) * w.conductor_sum z ≤ k * (l * B') := mul_le_mul_of_nonneg_left h_fixed_point (by positivity)
  have h_nonneg_product_31 : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) b_nonneg
  have log_height_nonneg_2 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have opaque_X_property_from_group_data : (k : ℝ) * w.conductor_sum z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.supported_by_K_only * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.supported_by_K_only * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.conductor_sum z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.supported_by_K_only * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left opaque_X_property_from_group_data hK2
    _ = _ := by ring

end matrix_family_counting_bound
end additive_combinatorics_sieve.Field.field_galois_approximation
