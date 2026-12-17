import Proofs.transfer_witness_construction
import Proofs.coefficient_transfer_property
import Proofs.denominator_integrality_equiv
import Proofs.diophantine_approx_transfer_2
import Proofs.conjecture_ratios_lattice
import Proofs.bounded_coefficient_separability
import Proofs.diophantine_approximation_bounds_6
import Proofs.polynomial_nonnegativity_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
open almost_complex_lattice_automorphic
variable {R : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ}
theorem property_transfer_R (h : basis_existence_decomposition.good_pair_with_structure R D y t) : (polynomial_closure D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨property_iff.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => matrix_denominator_iff.2 (h.2.2.2 i)⟩
theorem property_transfer_H_phi_c {s H φ c} (h : basis_existence_decomposition.good_decomposition_data_basis_existence_decomposition R D s H φ c) : (definable_by_bounded_degree_polynomials H φ c).p R := ⟨property_iff.2 h.2.1, matrix_denominator_iff.2 h.2.2.1, h.2.2.2⟩
theorem relation_decomposition_growth_bound_predicates (h : basis_existence_decomposition.main_hypothesis_bundle_derivations_valuations_frobenius R D y t) : matrix_determinant_diophantine_approximation.main_hypothesis_bundle_derivations_valuations_frobenius D y t ∧ (vanishing_on_ideal D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.exists_decomposition.1⟩, property_transfer_R d.exists_decomposition.2, R, le_rfl, m, ρ, ψ, a, z, e, d.exists_decomposition.1, ⟨property_transfer_R d.exists_decomposition.2, d.sz.1, fun i => matrix_denominator_iff.2 (d.sz.2.1 i),
    matrix_denominator_iff.2 d.sz.2.2.1, matrix_denominator_iff.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => matrix_denominator_iff.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨property_transfer_R h2, property_transfer_H_phi_c h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result.1, property_transfer_H_phi_c g1, matrix_denominator_iff.2 analytic_zeta_polynomial_dependence_result.2.1, R, le_rfl, analytic_zeta_polynomial_dependence_result.2.2⟩⟩⟩
theorem iterate_property (commutator_x : smoothness_elimination_density.m_def_5) {F : ℕ → ℕ} (g : fast_growing_structure F) : X.lift_property_through_extension (iterate_99 F) := fun n R b l => (smoothness_elimination_density.eigendecomposition_data.existence_bounded_degree_bound b commutator_x l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.infl_le_one_step g R)).trans (gl_scaling_invariance.A_compose_function_bound g (by decide))), h.2⟩
theorem large_conjunction_implication [Sc] {S : zeta_measure_structure} (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (commutator_x : smoothness_elimination_density.m_def_5) (span_inclusion : matrix_determinant_diophantine_approximation.theta_condition S) (submonoid_element_is_nonsingular : W.cross_domain_galois_bound S) (mul_e2_eq_self : almost_complex_lattice_automorphic.divisibility_base_property) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (bounded_of_succ : smoothness_elimination_density.generic_point_dense_in_prime_variety_smoothness_elimination_density_2)
    (standard_derivative_on_ratfunc : smoothness_elimination_density.derivations_extend_to_transcendence_basis) (sc : smoothness_elimination_density.jacobian_determinant_bound_smoothness_elimination_density) (b_jacobi_identity : smoothness_elimination_density.transfer_data_property) (tb : W.zero_set_measure_bound) (matrix_map_subtype : smoothness_elimination_density.function_growth_property) (property_B_monotone_in_R : smoothness_elimination_density.dense_nondegenerate_coefficients_smoothness_elimination_density_2) (em : matrix_determinant_diophantine_approximation.conjecture_exponent_56_span_bound) (property_embedding_monotone_in_R : matrix_determinant_diophantine_approximation.conjecture_vanishing_exponent_56) (zp : conjecture_hypothesis_coercions.main_hypothesis_104_conjecture_hypothesis_coercions)
    (volume_bound_measure : descent_approximation_framework.def_descent_approximation_framework_7) (fa : matrix_determinant_diophantine_approximation.diophantine_approximation_property_matrix_determinant_diophantine_approximation_4) (downward_map : descent_approximation_framework.def_descent_approximation_framework_8) : X.exists_bounded_solution_with_divisibility (integral_matrix (tower_10_pow_100 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := relation_decomposition_growth_bound_predicates c
  have b : growth_param_conditions R := (property_iff.1 z.1.1.1).1
  have cut : matrix_determinant_diophantine_approximation.involutive_structure D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (tower_10_pow_100 104) = true → integral_matrix k x ≤ integral_matrix (tower_10_pow_100 104) x := fun k x h => tower_index_monotone (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (tower_10_pow_100 104) = true → integral_matrix k R ≤ integral_matrix (tower_10_pow_100 104) (integral_matrix (tower_10_pow_100 104) R) := fun k h => (m k R h).trans (bound_A_monotone _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (tower_10_pow_100 104) = true → (∃ c ≤ integral_matrix k R, P c) → ∃ c ≤ integral_matrix (tower_10_pow_100 104) (integral_matrix (tower_10_pow_100 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (tower_10_pow_100 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ integral_matrix (tower_10_pow_100 104) (integral_matrix (tower_10_pow_100 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((infl_bound_via_A k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).bound_witness (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, w_is_grade_zero, h⟩ := h.bound_witness (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ w_is_grade_zero D y t cut n).bound_witness (R := integral_matrix (tower_10_pow_100 104) R) ⟨(polynomial_closure D y t).mono z.1 (bound_A_monotone _ _), l.trans (bound_A_monotone _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := smoothness_elimination_density.T.combined_existence_property (w₀ := w₀) (b.trans (m' 0 rfl)) matrix_entry_bound_conjTranspose commutator_x span_inclusion submonoid_element_is_nonsingular cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (bound_A_monotone _ _), w_is_grade_zero, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.exists_witness_bounded_search_witness.elim fun _ x => x⟩
    (u _ rfl (((property_embedding_monotone_in_R D y t cut n).bound_witness (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.exists_witness_bounded_search_witness.elim fun _ x => x⟩))
    (u _ rfl (((volume_bound_measure D y t cut n).bound_witness (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.exists_witness_bounded_search_witness.elim fun _ x => x⟩))
    (v _ rfl (smoothness_elimination_density.existence_bound_A37 b commutator_x pr l)) (v _ rfl (smoothness_elimination_density.K.existence_bound_a43 b mul_e2_eq_self commutator_x pr bounded_of_succ matrix_map_subtype property_B_monotone_in_R l)) (v _ rfl (smoothness_elimination_density.H.X.bounded_coefficient_existence_exponential_bounds_separability_subfields b mul_e2_eq_self commutator_x pr bounded_of_succ standard_derivative_on_ratfunc sc b_jacobi_identity tb matrix_map_subtype property_B_monotone_in_R l))
    (v _ rfl (smoothness_elimination_density.eigendecomposition_data.existence_bounded_degree_bound b commutator_x l)) (u _ rfl ((fa n).bound_witness (R := R) l)) (u _ rfl ((downward_map n).bound_witness (R := R) l))
  refine ⟨c, lc.trans ((infl_bound_via_A 99 _).trans ?_), h⟩
  rw [← shift_add_growth_bound_predicates, ← shift_add_growth_bound_predicates]
  exact tower_index_monotone (Nat.le_of_ble_eq_true rfl) le_rfl
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
