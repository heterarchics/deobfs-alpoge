import Proofs.valuation_covering_conditions
import Proofs.valuation_subring_denominators

set_option autoImplicit false
namespace transcendence_main_conjectures.submodule_ideal_and_valuation_bounds.W
open Set
open transcendence_main_conjectures.W (bounded_by_m E hensel_lift_main ratio_shift_condition)
theorem tower_growth_lower_bound (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : bounded_by_m 7 3 s (s ^ 4 + 1) := .step_succ (.pow .le_of_le_R .le_of_le_default)
  have n : bounded_by_m 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.le_of_le_R le_rfl) (.mul (.le_of_le_R le_rfl) (.mul (.le_of_le_R le_rfl) (.mul t t)))
  exact bounded_by_m.mono (j := 9) (.add (.pow .le_of_le_default n) (.mul n (bounded_by_m.add t t).mono))
theorem bounded_extension_from_three_hypotheses (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2) (W_main_result_from_multiple_hypotheses : transcendence_main_conjectures.W.ideal_membership_transfer_ackermann_growth_bounds_2) : transcendence_main_conjectures.W.bounded_extension_property_ackermann_growth_bounds_2 := by
  refine ⟨_, tower_growth_lower_bound, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ι _ ξ top cs x1 rel color_branch_selection
  obtain ⟨μ, _, w, h_homogeneous_dynamics, r1, r2, real_inequality_convexity⟩ := make_instance (n := s ^ 4) ξ
  replace h_homogeneous_dynamics := h_homogeneous_dynamics.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, zmod4_eval_ring_hom, ch⟩ := exists_product_spanning_family_with_valuation_property w
  have d := main_result_instance_height_and_bounded_denominators k K
  have d1 : ∀ a, hensel_lift_main k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, hensel_lift_main k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, hensel_lift_main k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases real_inequality_convexity i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have two_le_W3_two_pow_2 := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos h_homogeneous_dynamics), x, r1.trans zmod4_eval_ring_hom, ((d ι _ ξ x _ _).2.1 two_le_W3_two_pow_2).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ h_homogeneous_dynamics))),
    fun m g h => W_main_result_from_multiple_hypotheses k K fg σ z D teichmuller_rep_eval ι ξ top s m g x1 rel color_branch_selection fun O u y i transcendence_basis_valuation_lt_one c => ?_⟩
  obtain ⟨b, index_three, unit_submodule_one, hb⟩ := ch O
  have valuation_subring_from_family := (monomial_weight k K fg σ O u i transcendence_basis_valuation_lt_one).2.1
  rcases c with ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ | c
  · choose J left_kernel_of_one_minus_eps using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (matrix_divisibility_implies_subspace_preservation.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext left_kernel_of_one_minus_eps
    exact h O b J ⟨⟨index_three, unit_submodule_one, u, i, transcendence_basis_valuation_lt_one, fun j n => hb _ (r1 (c1 j n)) (valuation_subring_from_family j)⟩, .inl matrix_divisibility_implies_subspace_preservation⟩
  · have adjusted_weight : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J left_kernel_of_one_minus_eps using fun a => hb (u a) (adjusted_weight a) (valuation_subring_from_family a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext left_kernel_of_one_minus_eps
    exact h O b J ⟨⟨index_three, unit_submodule_one, _, i, transcendence_basis_valuation_lt_one, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => zmod4_eval_ring_hom (adjusted_weight j), i, transcendence_basis_valuation_lt_one⟩⟩
end transcendence_main_conjectures.submodule_ideal_and_valuation_bounds.W
