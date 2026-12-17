import Proofs.bounded_function_membership
import Proofs.analytic_root_trivialization
import Proofs.local_trivialization_chart

noncomputable section

open Set

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

open analytic_root_trivialization in
theorem box_twist_len_implies_separable_root_fibration : box_twist_condition_implies_separable_root_fibration := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := norm_scaling_under_isomorphism l hU hE
  have hΔ : ∀ ξ : lifting_data_valuation_ring_axioms 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (lift_to_extended_index ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.fiber_of_p (lift_to_extended_index ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, eval_rename_projection, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : discriminant_separability_condition U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : lifting_data_valuation_ring_axioms 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v frame_derivative_formula =>
    (existence_specialization_t hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [projection_first_component]; exact ⟨frame_derivative_formula, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, frame_derivative_formula⟩ := submodule_generation_predicate.exists_eval_ne_zero_charZero hU.1
    obtain ⟨t, ht⟩ := ht v frame_derivative_formula
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨discriminant_root_set U u _, ⟨hU, trivialization_satisfies_covering_condition l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, coordinate_function_membership hk (second_projection_satisfies_property l hk hU hu' hs h₀) fun p =>
      polynomial_times_function_membership (hu p) (first_projection_lift_property l hk hU hu' hs h₀ (hu' p)), fun f hf => first_projection_lift_property l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (projection_first_component _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact aeval_nonvanishing ht

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
