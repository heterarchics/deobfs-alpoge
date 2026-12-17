import Proofs.growth_bound_predicates_2
import Proofs.integral_closure_basis
import Proofs.bounded_geometry_decomposition
import Proofs.centralizer_adjoin_approx
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
open almost_complex_lattice_automorphic Polynomial
variable {R : ℕ}
theorem prop_implies_succ {q : ℚ} (h : (theta_function_properties_trace_identities_and_valuation_bounds q).p R) : vanishing_ideal_cone_geometry R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem trace_quadratic_form_ratio {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : (theta_function_properties_trace_identities_and_valuation_bounds q).p R := ⟨by have := (almost_complex_lattice_automorphic.centralizer_adjoin_approximation.rational_predicate_implication h).1; show q.num.natAbs ≤ R; omega, (almost_complex_lattice_automorphic.centralizer_adjoin_approximation.rational_predicate_implication h).2⟩
theorem matrix_denominator_iff {σ τ : Type} {A : Matrix σ τ ℚ} : (theta_function_properties_trace_identities_and_valuation_bounds A).p R ↔ neighborhood_structure R A := ⟨fun h i j => prop_implies_succ (h i j), fun h i j => trace_quadratic_form_ratio (h i j)⟩
theorem property_iff {D : data_bundle_almost_complex_lattice_automorphic} : (theta_function_properties_trace_identities_and_valuation_bounds D).p R ↔ bounded_integral_element_bounded_integrality D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (lift_family_to _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem sigma_invariant {n : ℕ} {y : vec_2 n ℝ} : (lift_family_to y).p R ↔ coordinate_integrality ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem denominator_monotone {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : vanishing_ideal_cone_geometry R x) (l : R ≤ R') : vanishing_ideal_cone_geometry R' x := (lift_family_to fun _ : Unit => x).mono (fun _ => h) l ()
theorem alt_denominator_iff {D : data_bundle_almost_complex_lattice_automorphic} : (is_algebraic_relation D).p R ↔ basis_existence_decomposition.exists_good_structure_data R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨property_iff.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, denominator_monotone h.2 l⟩), fun i => ⟨(lift_family_to _).mono (f i).1 l, (lift_family_to _).mono (f i).2 l⟩⟩,
  fun h => ⟨property_iff.2 h.1, R, le_rfl, h.2⟩⟩
theorem p_in_unit_ball_from_condition {D : data_bundle_almost_complex_lattice_automorphic} {y t} (h : basis_existence_decomposition.good_pair_with_structure R D y t) : (polynomial_closure D y t).p R := ⟨alt_denominator_iff.2 h.2.1, h.2.2.1, fun i => matrix_denominator_iff.2 (h.2.2.2 i)⟩
theorem pred_D_implies_pred_H {D H : data_bundle_almost_complex_lattice_automorphic} {t φ c} (h : basis_existence_decomposition.good_decomposition_data_basis_existence_decomposition R D t H φ c) : (definable_by_bounded_degree_polynomials H φ c).p R := ⟨property_iff.2 h.2.1, matrix_denominator_iff.2 h.2.2.1, h.2.2.2⟩
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {m k : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a e : sq_matrix m ℚ} {y : vec_2 D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem pred_rho_implies_pred_phi (h : basis_existence_decomposition.good_automorphism_extension R ρ ψ a y φ e) : (construct_step_element ρ ψ a φ e).p R := ⟨matrix_denominator_iff.2 h.2.1, R, le_rfl, h.2.2⟩
theorem pred_phi_and_u_implies_relation (u : matrix_determinant_diophantine_approximation.good_action_structure ρ ψ a y φ e) (h : (construct_step_element ρ ψ a φ e).p R) : basis_existence_decomposition.good_automorphism_extension R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, matrix_denominator_iff.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => denominator_monotone ((p i j).2 μ) l⟩, q⟩
end
theorem pred_D_y_t_conjunction {D : data_bundle_almost_complex_lattice_automorphic} {y t} (h : basis_existence_decomposition.main_hypothesis_bundle_derivations_valuations_frobenius R D y t) : matrix_determinant_diophantine_approximation.main_hypothesis_bundle_derivations_valuations_frobenius D y t ∧ (vanishing_on_ideal D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, p_in_unit_ball_from_condition d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨p_in_unit_ball_from_condition d.2, s.1, fun i => matrix_denominator_iff.2 (s.2.1 i), matrix_denominator_iff.2 s.2.2.1,
    matrix_denominator_iff.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => matrix_denominator_iff.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨p_in_unit_ball_from_condition h2, pred_D_implies_pred_H h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result.1, pred_D_implies_pred_H g1, pred_rho_implies_pred_phi analytic_zeta_polynomial_dependence_result⟩⟩⟩
theorem pred_D_implies_relation {D : data_bundle_almost_complex_lattice_automorphic} (h : (theta_function_properties_trace_identities_and_valuation_bounds D).p R) : growth_bounds_and_global_properties.bounded_by_s_class R D := ⟨(property_iff.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (property_iff.1 h).2.1.2 i j k⟩
abbrev scaled_matrix {F : ℕ → ℕ} (g : fast_growing_structure F) : Sc := ⟨F, g.mono, fun R => (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (j := 1) (by decide)).trans (g.le R)⟩
theorem iterate_eq_power_99 (F : ℕ → ℕ) (i : ℕ) : iterate_99^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem lower_bound_iterate {F : ℕ → ℕ} (g : fast_growing_structure F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @integral_matrix (scaled_matrix g) (tower_10_pow_100 h) R ≤ iterate_99^[i] F R := by
  rw [iterate_eq_power_99]
  exact @tower_index_monotone (scaled_matrix g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem x_9_is_monotone : fast_growing_structure (integral_matrix 9) := ⟨fun _ _ => tower_index_monotone le_rfl, infl_bound_via_A 9⟩
theorem iterate_on_9 (R : ℕ) : iterate_99 (integral_matrix 9) R = integral_matrix 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
