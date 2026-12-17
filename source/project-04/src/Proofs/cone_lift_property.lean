import Proofs.cone_generator_growth
import Proofs.valuation_growth_lift_bounds

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates
open bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds (cone_inv_membership ratio_of_growing_elements)

theorem cone_lift_property : cone_lift_property_1 := by
  intro present dual ext pole G G' hL f_is_additive main_result_height_bound_roth_theorem_6 alg model s n m N r X e t hs he ht hm f hfe nonvanishing_log_representation O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, weighted_monomial_function⟩ := present.cone_generator_existence X hs
  have h₁ : s ≤ G (G s) := hG.le_iterate_self 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := iterate_bound_two_b_plus_two hG s
  obtain ⟨hP, hD⟩ := transcendence_cone_data.pair_preserves_structure_under_map h₀ hx top hT (s := G (G s)) ⟨weighted_monomial_function.1.trans h₂, fun b => evaluation_divisibility_monotone h₂ (weighted_monomial_function.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => evaluation_divisibility_monotone (hL.le (i := 2) h₂ (by norm_num)) (weighted_monomial_function.2 _)⟩, by simp [transcendence_cone_data.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have explicit_5x5_matrix : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := valuation_bound_with_iterated_growth dual ext pole hG f_is_additive main_result_height_bound_roth_theorem_6 alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ evaluation_divisibility_monotone (hG.lower_tail_sup _).le (cone_inv_membership f_is_additive E (he.2 i))) (inv_ne_zero explicit_5x5_matrix) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ ratio_of_growing_elements hG f_is_additive E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [transcendence_cone_data.pair_degree_function_equality, transcendence_cone_data.Le] using
        nonvanishing_log_representation O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ evaluation_divisibility_monotone h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => evaluation_divisibility_monotone (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [transcendence_cone_data.pair_degree_function_equality, transcendence_cone_data.Le] using hle⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
