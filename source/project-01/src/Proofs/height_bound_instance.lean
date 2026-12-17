import Proofs.number_field_height_bound_3
import Proofs.valuation_height_estimates

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.def_main_hypothesis_B
open Fintype (card)

theorem height_bound_prop_instance : height_bound_prop_number_field_height_bound := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA h_threshold_pos hreg
  have hz : ∀ k, bounded_rational_expression 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using valuation_variable_ge_one (w := w) (ζ k)
    · exact valuation_zero_ge_all 1
  have hypothesis_name := hreg.2.2 l
  unfold structure_submodule_embedding_data.coeff_in_W_of_sum_mem at hypothesis_name
  have h_poly_coeff_nonneg : bounded_height_framework_2.V.poly_eval_via_split_hom c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hypothesis_name; exact hypothesis_name rfl
  have hB0 : bounded_height_framework_2.V.poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hypothesis_name; exact hypothesis_name rfl
  have subalgebra_le_e := approx_monotone_in_bound_v2 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (height_composed_eval c t φ hφ h_threshold_pos hA)
  have hb_applied := approx_monotone_in_bound_v2 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (height_composed_eval c t φ hφ h_threshold_pos hB)
  have hsA := height_main_estimate 𝒮 c t ϑ _ φ hφ hz h_threshold_pos hA hW hreg.2.1
  have hsB := height_main_estimate 𝒮 c t ϑ _ φ hφ hz h_threshold_pos hB hW hreg.2.1
  have key := valuation_mul_add_valuation_height_estimates (valuation_variable_ge_one (w := w) i)
    (height_sub_valuation_height_estimates (divide_by_nonzero hsA subalgebra_le_e h_poly_coeff_nonneg) (divide_by_nonzero hsB hb_applied hB0))
  refine approx_monotone_in_bound_v2 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
