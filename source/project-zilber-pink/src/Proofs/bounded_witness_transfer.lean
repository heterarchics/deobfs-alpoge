import Proofs.polynomial_growth_bound_4
import Proofs.jacobian_pullback_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.galois_descent_valuation
open Matrix W
theorem bounded_witness_transfer {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (jac : transfer_data_property) {n : ℕ} (unit_factor_two : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : diophantine_approximation_transfer_polynomial_coefficient_bounds_approximation => h n) c) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : comparison_with_auxiliary_multiplier => h n) c := by
  obtain ⟨c, s₀, H⟩ := unit_factor_two
  replace H := fun D => H D
  refine ⟨3 * c + 1, fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) s₀) (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam h_poly_witness B N ν l m m' k k' b triangular_action_conditions weight_bound_mul e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have kappa_injective : ∀ D : data_bundle_almost_complex_lattice_automorphic, 0 < (transpose_relation D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.M_nonsingular (R := ℚ) D.mem)))
  have monomial_to_poly : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {r M w} {z : _ → Fin r → ℂ} {β lam}, transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos triangular_action_conditions 2) (kappa_injective D')
  have le := main_inequality_bound_quadratic_form_packing_bounds c b triangular_action_conditions weight_bound_mul (kappa_injective D) (kappa_injective D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_poly_witness B _ ν l l' m m' b L1 weight_bound_mul e e' (monomial_to_poly a) (monomial_to_poly a')
  obtain ⟨d', h_finrank_nonneg_2, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_poly_witness lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (kappa_injective D)) weight_bound_mul e' e
    (monomial_to_poly a') (monomial_to_poly a)
  refine ⟨d * d', mul_ne_zero d0 h_finrank_nonneg_2, height_mul_le_sum hd hd' le, fun α i bounded_of_succ c1 c2 => ?_⟩
  obtain ⟨α', i', h_single_index, i_two_ge_one, inv_gamma_mul_eq_one⟩ := full_rank_square_matrix_invertible i bounded_of_succ L1
  obtain ⟨J, t⟩ := jacobian_existence_for_domain_map jac i bounded_of_succ triangular_action_conditions a.1 a'.1
  obtain ⟨J', t'⟩ := jacobian_existence_for_domain_map jac i' h_single_index L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_poly_witness ^ w / lam ^ w') e'.pos.2.2.2.1
  have abs_le_one_cases := relation_pullback_along_surjection c2 t'.on.1 t'.on.2
  simp only [inverse_matrix_apply_cancel i_two_ge_one] at abs_le_one_cases
  obtain ⟨φ, f, g⟩ := t.jet_implies.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    combined_height_bound_with_jacobian (J' := fun y => J' (integrality_conditions_main α y)) (h _ J t c1) (fun j => property_preserved_under_pullback (h' _ J' t' abs_le_one_cases j) le_rfl t.on.1 fun y _ => by rw [inverse_matrix_apply_cancel inv_gamma_mul_eq_one])
      hd hd' le a.2.1 a'.2.1 hρ (coprime_val_eq_one t t' (inverse_matrix_apply_cancel inv_gamma_mul_eq_one) e' a'.1)⟩
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.galois_descent_valuation
