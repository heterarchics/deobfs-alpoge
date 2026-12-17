module
public import Proofs.vojta_integral_functional
public import Proofs.eventual_field_threshold
public import Proofs.span_approximation
public import Proofs.field_ext_coprime
public import Proofs.near_optimal_point_existence
public import Proofs.truncation_boundedness

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem eventually_h_holds : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.perturbation_existence_property_field_ext_reduction_map supported_by_K_only := by
  obtain ⟨C, hC⟩ := diophantine_approximation_main_lemma.main_lower_bound_diophantine_approximation_main_lemma h
  refine ⟨C, fun supported_by_K_only supported_by_k_3 => ?_⟩
  intro S₀ R B κ δ J I' h_regulator_bound h_shifted_arg_fin left_kernel_of_one_minus_eps hB h_disjoint_2 hR hB0 hκ h_kappa_ge_one hδ height_discriminant
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have h_unit_valuation : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have h_staircase_3 : step_function_is_staircase S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := h_shifted_arg_fin
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨pure_shimura_bounds_composite_structure, ⟨h_k_2, h_16, K, hK, hKI⟩, orthogonal_nilpotent, h_bound_3, exists_orthogonal_nilpotent_element⟩ :=
    diophantine_approximation_main_lemma.existence_of_near_optimal_point
      {u : h.W.M.F | h.finite_step_range_condition u ∧ step_function_is_staircase u δ (R + 1) ∧ ∃ K : Finset pair_index_type_entropy_decomposition_determinant, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K u ∧ Disjoint K I'}
      h.conductor_sum (fun u hu => h.functional_nonneg hu.1) ⟨h_regulator_bound, h_staircase_3, J, left_kernel_of_one_minus_eps, h_disjoint_2.symm⟩ hB hs
  refine ⟨pure_shimura_bounds_composite_structure, h_k_2, h_16, ⟨K, hK, hKI⟩, ?_, orthogonal_nilpotent, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist pure_shimura_bounds_composite_structure S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := pure_shimura_bounds_composite_structure) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC pure_shimura_bounds_composite_structure R ((B + 3) / κ) δ K I' h_k_2 h_16 hK hKI hR h_unit_valuation hδ (hinv ▸ height_discriminant)
      (fun u hu1 hu2 hu3 => exists_orthogonal_nilpotent_element u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right supported_by_k_3 hl
    nlinarith

end masking_structure

end additive_combinatorics_sieve.Field
