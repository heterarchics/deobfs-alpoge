import Proofs.number_field_height_bound_3

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
open bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3 (poly_inequality_two_n_plus_one thousand_le_double_iterate)

namespace coefficient_product_bounds_2

theorem coeff_bound_fn_pos (M g : ℕ) : 1 ≤ option_elimination_reduction.aux_bound_exp M g := by
  unfold option_elimination_reduction.aux_bound_exp
  exact Nat.one_le_pow _ _ (by omega)

theorem product_bound_inequality_coefficient_product_bounds_2 (P E graded_submodule_family H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (h_s_upper_bound : S ≤ graded_submodule_family * (graded_submodule_family * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + graded_submodule_family ^ 2) * (H + e₀) := by
  have h_one_le_prod : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + graded_submodule_family ^ 2) * H := by nlinarith
  have term_wlvqbu : 1 ≤ 1 + graded_submodule_family ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + graded_submodule_family ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + graded_submodule_family ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + graded_submodule_family ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end coefficient_product_bounds_2

open coefficient_product_bounds_2 in
theorem bounded_error_growth_condition_proved : coefficient_product_bounds_2 := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS h_s_upper_bound
  have hK : G g * (1 + (tower_bound_exponent_number_field_height_bound G g m r s + 2) ^ 6 *
      option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    poly_inequality_two_n_plus_one h g m r s hs ha
  have bilinear_form_action_on_e_j := coeff_bound_fn_pos (G (G (G g))) (G (G (G g)))
  have h_thousand_le : (1000 : ℝ) ≤ G g := by exact_mod_cast thousand_le_double_iterate h.1 g
  set N := tower_bound_exponent_number_field_height_bound G g m r s
  set C_times_plus_T_pow := option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2) with h_k_def
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : height_bound_real_value G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((C_times_plus_T_pow : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨valuation_subring_integral, hTK⟩ := product_bound_inequality_coefficient_product_bounds_2 (((N : ℝ) + 2) ^ 6) ((C_times_plus_T_pow : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast bilinear_form_action_on_e_j)) hH he₀ hS h_s_upper_bound
  have contrapositive_vanishing_witt_vector : ((N : ℝ) + 2) ^ 6 * (C_times_plus_T_pow : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [h_k_def]; push_cast; ring
  rw [contrapositive_vanishing_witt_vector, ← hT] at hTK
  rw [← hT] at valuation_subring_integral
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_nonneg_13 : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr h_nonneg_13
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_nonneg_13
    linarith
  · rw [abs_of_nonneg valuation_subring_integral]
    calc (G g : ℝ) * (H + height_bound_real_value G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
