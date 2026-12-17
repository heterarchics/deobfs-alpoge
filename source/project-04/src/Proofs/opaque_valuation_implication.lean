import Proofs.transcendence_conditions
import Proofs.delta_integrality

set_option autoImplicit false
namespace transcendence_main_conjectures.delta_integrality_discriminant
open derivation_approximation_framework reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Set

theorem opaque_implication_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (main_result_12 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) : transcendence_main_conjectures.valuation_inequality_step_transcendence_main_conjectures := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨index_three, reduction_maps_element_into_image, u, i, d, hu⟩ eval_shifted un kernel_induced_distance le
  obtain ⟨o, -, -, up, -⟩ := valuation_extension_property_instance k K fg σ O u i d
  obtain ⟨kronecker_delta_index, mk_valuation_data_entropy_decomposition_determinant, -⟩ := main_result_12 k K fg σ z D f O _ o.2 eval_shifted
  obtain ⟨g1, g2⟩ := advance_and_pair lifted_char_poly_eval derivation_valuation_dichotomy shift_deriv height_function_diameter_properties_from_analyticity f index_three (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu kronecker_delta_index kernel_induced_distance
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 index_three
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (reduction_maps_element_into_image j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ index_three) (pow_ne_zero _ kronecker_delta_index)
  have inv_fun_decode : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : uniform_random_variable O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, derivation_value_valuation_bound⟩ := full_closure_structure_instance lifted_char_poly_eval shift_deriv f (up π un) p
    have height_data_distance := drop o.2 (derivation_value_valuation_bound i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ inv_fun_decode, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D (Function.update u i π)) := by
      simpa using ((height_function_diameter_properties_from_analyticity k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, eval_shifted.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), injective_update f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (wronskian_det_derivation_valuation_bounds_6 D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl height_data_distance)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ inv_fun_decode] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end transcendence_main_conjectures.delta_integrality_discriminant
