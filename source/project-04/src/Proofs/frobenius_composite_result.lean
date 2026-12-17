import Proofs.bounded_degree_family_2
import Proofs.transcendence_basis_rank_bound

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.weierstrass_approx_rank.V
open derivation_approximation_framework
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem V_property_from_conditions (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (down : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (pow : derivation_approximation_framework.steinberg_definition) (cmp : derivation_approximation_framework.property_closed_under_supremum) (gal_action_on_points : derivation_approximation_framework.torus_fourier_theta_series) : transcendence_main_conjectures.V.main_theorem_hypotheses_bounded_degree_family_properties := by
  intro monomial_weight modular_forms_powers_implies_opaque_proposition V_from_conditions en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ property_transfer_to_module g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have := char_zero_extension k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine rank_bound_induction (q := dual_algebraic_closure_Q) (s := s) sub down to_function pow cmp gal_action_on_points (IsAlgClosed.lift (R := ℚ) (S := dual_algebraic_closure_Q) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ lattice_height_bound d₀ compat_cond g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ property_transfer_to_module g
  have := char_zero_extension dual_algebraic_closure_Q k₀
  have := char_zero_extension k₀ Ω₀
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := d₀.basis_2
  obtain ⟨D, linear_combination_derivatives_root_height_bounds_3, -⟩ := (lifted_char_poly_eval Ω₀ R₀ complex_expression_le_bound _ y₀ box_scalar_multiple).1
  obtain ⟨derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := transcendence_basis_extension_with_finite_rank_bound d₀.independent_2 d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (V_from_conditions (modular_forms_powers_implies_opaque_proposition monomial_weight) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D card_le_two_pow_threshold box_power linear_combination_derivatives_root_height_bounds_3 compat_cond g₀ ⟨c1.trans c2, derivation_pair_in_closure, total_scale, lattice_height_bound, power_p_minus_one_in_closure, four_vector_interleave⟩
  exact ⟨m, m0, (le_of_le_default rfl u).trans hn, h⟩
end transcendence_main_conjectures.weierstrass_approx_rank.V
