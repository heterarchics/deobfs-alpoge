module
public import Proofs.valuation_comap_transfer
public import Proofs.inflatable_function_bounds
public import Proofs.place_absolute_value
public import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.distance_completeness.nonarchimedean_root_bounds

namespace nonarchimedean_root_bounds

theorem val_rat {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : pointed_stalk_hom K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates.valuation_agrees_with_phi z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates.valuation_agrees_with_phi z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates.valuation_preserves_multiplication_algebraic_independence_derivations_2 z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem auxiliary_seq_monotone {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    defect_quantity v M ≤ defect_quantity v M' := by
  unfold defect_quantity
  split_ifs <;> first | exact le_rfl | exact h

end nonarchimedean_root_bounds

theorem implication_chain_one_instance_valuation_wronskian_derivation_main : nonarchimedean_root_bounds := by
  intro _ G G' h_inj_result intro_hypothesis_2 mem_v E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := h_inj_result.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates.iterate_monotone_teichmuller_lift_construction_3 hG hi g).trans (h_inj_result.2 g)
  set c : ℚ := loc_scale g w with h_c_def
  have hc0 : c ≠ 0 := by
    rcases place_dependent_factorial_power_cases g w with h | h <;> rw [h_c_def, h] <;> positivity
  obtain ⟨weighted_monomial_function, h_vol_bound⟩ := inflatable_scaling_consequence hG intro_hypothesis_2.1 E g a ha c (place_dependent_factorial_power_cases g w)
  have hg₁ : g ≤ G^[4] g := bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates.iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 4) g
  have hb₁ : E.good_tuple_structure_truncated_gauge_approximation (G^[4] g) b := field_elem_degree_monotone E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : exponent_bound_membership (G (G^[4] g)) E.y z := field_hom_degree_antitone (h5 ▸ hle 5 (by norm_num)) hz
  have h_c_in_o : (c : E.K) ∈ z.A := hz _ (evaluation_divisibility_monotone (hle 4 (by norm_num)) h_vol_bound)
  have h_a_in_z : ∀ i, a i ∈ z.A := fun i => hz _ (evaluation_divisibility_monotone ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have h_j_bound_5 : ∀ i, place_to_absolute_value w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates.valuation_preserves_multiplication_algebraic_independence_derivations_2 z (h_a_in_z i) h_c_in_o, val_rat z c h_c_in_o]
    exact scaled_element_absolute_value_le_one w g _ (hw i)
  obtain ⟨N, hN, valuation_bound_submodule_2, k, hk⟩ := mem_v E (G^[4] g) α β (fun i => a i * c) b weighted_monomial_function hb₁
    (fun O h_rationals_in_o ha' => valuation_transfer_to_algebraic_closure a b c hc0 hO O h_rationals_in_o ha') F z (place_to_absolute_value w) hz₁
    h_j_bound_5
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, bound_mul_norm_inequality w valuation_bound_submodule_2 (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (auxiliary_seq_monotone _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end bounded_height_framework.distance_completeness
