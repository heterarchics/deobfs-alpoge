module
public import Proofs.binomial_cone_transform
public import Proofs.level_set_submodule
public import Proofs.measurable_indicator_ring

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.tor_inverse_pairing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem tor_at_zero_is_one (D : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : (X.sum_inr_zero_extension 0).tor p D s = 1 := by
  apply Units.ext
  rw [filtration_pair.tor_coe, Units.val_one]
  unfold equivariant_zeta_structure.sum_inr_zero_extension
  rw [factors_through_composition (X.satisfies_C_condition 0) ((periodic_function_ring.is_simple_periodic_function_ring p D).map fun i => (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ i)]
  have hf : ((fun a => (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ floor_scaled_power_filtration_pair_tov_chain p D a) ∘ integral_step_def 0) = 1 := by
    funext x
    have hl : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def 0 x = 0 := by
      unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
      exact Finsupp.sum_zero_index
    have h_floor_scaled_zero : entropy_decomposition_determinant.module_map_teichmuller.floor_scaled_power_filtration_pair_tov_chain p D 0 = 0 := by
      unfold entropy_decomposition_determinant.module_map_teichmuller.floor_scaled_power_filtration_pair_tov_chain
      simp
    simp only [Function.comp_apply, hl, h_floor_scaled_zero, Pi.one_apply, zpow_zero]
  rw [hf, integral_one_module_map_teichmuller]

theorem tor_inverse_pairing_2 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : eventually_bounded_family (X.sum_inr_zero_extension k) p y) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D (t i)) • y D i := by
  have directed_by_r : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.sum_inr_zero_extension k').commutes_with_all_tovs (((X.sum_inr_zero_extension (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.sum_inr_zero_extension k').commutes_with_all_tovs ((X.sum_inr_zero_extension (-k)).tor p D (t i)).1 := by
      rw [filtration_pair.tor_coe]
      exact X.single_index_compatible_with_action k' (-k) _
    exact hc.renaming_inv
  have null_space_span_bound_bounded_integral_element := h.stdBasis_x (u := fun D i => ((X.sum_inr_zero_extension (-k)).tor p D (t i))⁻¹) (directed_by_r k)
  have hzk' := (equivariant_zeta_structure.neg_index_preserves_relation h).stdBasis_x (u := fun D i => ((X.sum_inr_zero_extension (-k)).tor p D (t i))⁻¹) (directed_by_r (-k))
  have S := equivariant_zeta_structure.tor_multiplicative_bound null_space_span_bound_bounded_integral_element hzk' t
  refine (approx_convergence.of_equality fun D i => ?_).trans (S.trans (approx_convergence.of_equality fun D i => ?_))
  · rw [add_neg_cancel, tor_at_zero_is_one X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end spectral_character_approximation.cone_evaluation_bounds.tor_inverse_pairing
