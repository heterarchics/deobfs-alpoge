import Proofs.center_membership
import Proofs.diophantine_approximation_exponent
import Proofs.closed_ball_equivalence
import Proofs.det_finrank_bounds
import Proofs.bounded_commutator_property
import Proofs.adic_boundedness_stages
import Proofs.exponential_growth_bound_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data fast_growing_bounds_algebraic.K rho_structure Ab
theorem submatrix_is_type_A : hypothesis_chain_to_special_submonoid := fun ch property_N lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 complex_analytic_bound to_onnf_abbrev D R c₀ h l => by
  have z := twist_unit h
  have b := gl_scaling_invariance.tower_one_lower_bound h.tower_one_lower_bound (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (sc_from_ack_two b).tower_10_pow_100 99 → Le R 120 P := fun p q => ⟨_, q.trans (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))), p⟩
  have := z.q_nonneg
  have := z.dt
  have : sc_reaches_class (sc_from_ack_two b) c₀ 0 := ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := Q_holds_for_large_primes (to_onnf_abbrev (Fin D.n × Fin D.n) _ (gl_scaling_invariance.tower_one_lower_bound b (j := 1)) (count_in_set (sc_from_ack_two b) _ 1))
  have : sc_reaches_class (sc_from_ack_two b) g 9 := ⟨g1.trans (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))⟩
  have : sc_reaches_class (sc_from_ack_two b) (Module.finrank ℝ (sq_matrix D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact count_in_set _ _ _⟩
  obtain ⟨u, u1, double_submodule_via_product⟩ := z.us
  have : sc_reaches_class (sc_from_ack_two b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := two_hypotheses_imply z
  obtain ⟨p, _, p2⟩ := ramsey_exists_extension lv z
  obtain ⟨t, _, t2⟩ := opaque_result z
  obtain ⟨n, _, shift_two⟩ := at_25 (s := sc_from_ack_two b) lv (finrank_bound_derivation_property_equivalence D) g2
  obtain ⟨k, _, matrix_left_inverse⟩ := main_implication_c_lie_algebra_norm_bounds (s := sc_from_ack_two b) (c₀ := c₀) le_H_plus_one_times_pi complex_analytic_bound e2 (condition_implies_derivation_property_equivalence double_submodule_via_product) p2 (x_25_property ch property_N z) shift_two
  exact ⟨le e2 (count_in_set _ _ _), le (finrank_bound_derivation_property_equivalence D) (count_in_set _ _ _), le (theorem_X_main g2) (count_in_set _ _ _), le (bounded_commutator_property lv equiv_preserves_unit_coordinate ramification_transfer_from_etale_localization (finrank_bound_derivation_property_equivalence D) t2) (count_in_set _ _ _),
    le (bounded_commutator_property_doubled lv galois_gl_finite_fiber_3 field_descent_valuation_3 (eigenvalue_submodule_operator_bound.det_nat_abs_bound D)) (count_in_set _ _ _), le (condition_implies_derivation_property_equivalence double_submodule_via_product) (count_in_set _ _ _), le matrix_left_inverse (count_in_set _ _ _)⟩
end fast_growing_bounds_algebraic.H.G
