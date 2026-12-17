import Proofs.coefficient_transfer_property
import Proofs.diophantine_approx_bound_4
import Proofs.bounded_coefficient_property
import Proofs.growth_function_iteration
import Proofs.existence_bound_properties
import Proofs.iterated_bound_transfer
import Proofs.bounded_degree_determinant
import Proofs.rapid_growth_sequences

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance bounded_approximation_properties_2 Matrix
open J (infl_le_one_step)
section
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def combined_property_def := diophantine_approximation_and_covering.uniform_property_wrapper F fun D _ b => h_structure D b ∧ bounded_integer_vector_property_bounded_approximation_properties_2 D b ∧ exists_le_witness b (apply_to_n (1 + D.n + D.n))
def triple_property : Prop := ∀ D n R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → n ≤ R → exists_le_witness (F R) (eval_triple_from S D n) ∧ exists_le_witness (F R) (exists_decomposition_with_denominator_bound S D) ∧ exists_le_witness (F R) (eval_conj_from_valuation_extension_auxiliary_evaluations_2 S D)
def of_galois_descent_iterated_bounds_2 := X.inductive_statement F (implication_via_conjunction_with_S_alt S)
def of_galois_descent_iterated_bounds_3 := X.inductive_statement F (apply_finite_coloring_units_to_D_g S)
def single_property : Prop := ∀ D n R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → n ≤ R → exists_le_witness (F R) (eval_conj_from_valuation_extension_auxiliary_evaluations_4 S D n)
end
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {R a b j n : ℕ} {P : ℕ → Prop}
theorem exists_le_witness.up (h : exists_le_witness a P) (l : a ≤ b) : exists_le_witness b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem exists_le_witness.approx_star (g : fast_growing_structure F) (i k : ℕ) (h : exists_le_witness (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : exists_le_witness (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem polynomial_evaluation_step (g : fast_growing_structure F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.iterated_ack5_le_ack6 g l R
theorem cast_to_complex (h : basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D) : bounded_integral_element_bounded_integrality D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.exists_decomposition.2.2.1.1
theorem bounded_family_degree_bound (h : basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D) : W.irreducibility_and_nonzero D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.exists_decomposition.1.cut.exists_decomposition.1
theorem lifting_with_ring_hom (nm : uniform_filtration_lift_structure F S) (s : bounded_integral_element_bounded_integrality D R) (l : F R ≤ b) : height_bound_with_degree_condition S D b := by
  obtain ⟨r, ⟨k, span_of_algebra_map_image, -, kappa_injective, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, span_of_algebra_map_image.trans l, kappa_injective, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => smoothness_elimination_density.K.bounded_fn_congr (matrix_determinant_diophantine_approximation.J.homogeneous_mv_poly_bound f p) e⟩⟩
theorem exists_bounded_solution_with_divisibility.coefficient_true_branch (h : exists_bounded_solution_with_divisibility S D n R) : quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem at_A11 (el : bounded_approximation_property_bounded_approximation_properties_2) (s : bounded_integral_element_bounded_integrality D R) : exists_le_witness (A 11 R) (apply_to_n (1 + D.n + D.n)) := by
  have f_preserves_bound := s.1
  have := s.2.1.1
  exact shifted_value (el _ (A 2 R) (tower_one_lower_bound f_preserves_bound) (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply mu f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound))
theorem theorem_a41_r_bound (el : bounded_approximation_property_bounded_approximation_properties_2) (eq : main_claim_30) (s : bounded_integral_element_bounded_integrality D R) : exists_le_witness (A 41 R) (adjoin_computation_bound_witness_extraction D) :=
  shifted_value (eq D _ (tower_one_lower_bound s.1) (implies_galois_descent_iterated_bounds_4 (monotone_in_rank_bound s (base_three_property_automorphism_valuation_transfer le_rfl))) (at_A11 el s))

theorem theorem_eq_g_property (el : bounded_approximation_property_bounded_approximation_properties_2) (eq : main_claim_30) (g : fast_growing_structure F) : diophantine_approximation_and_covering.main_claim_30 (iterate_99 F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := theorem_a41_r_bound el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have f_preserves_bound := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.cons_vector, v.aut⟩
theorem mk_derivative_from_leibniz (submatrix_2 : approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (el : bounded_approximation_property_bounded_approximation_properties_2) (ke : bounded_kernel_degree_bound) (pi : nonvanishing_integer_point) (eq : main_claim_30) (g : fast_growing_structure F) (gamma_existence_2 : polynomial_set_condition F) (pt : bounded_vector_congruence_condition F) : combined_property_def (iterate_99 F) :=
  fun D R b s l => by
  have l1 := (polynomial_evaluation_step g R 1 99).trans l
  have s1 := monotone_in_rank_bound s (infl_le_one_step g R)
  exact ⟨⟨s1.1.trans l1, implies_galois_descent_iterated_bounds_4 (monotone_in_rank_bound s1 l1), gamma_existence_2 D R b s l1, (exists_le_witness.approx_star g 0 99 (submatrix_2 D R s.1 (implies_galois_descent_iterated_bounds_4 s))).up l,
    (exists_le_witness.approx_star g 1 99 (pi ke D _ s1.1 (implies_galois_descent_iterated_bounds_4 s1) (pt D R _ s le_rfl))).up l, (exists_le_witness.approx_star g 0 99 (theorem_a41_r_bound el eq s)).up l⟩, pt D R b s l1,
    (exists_le_witness.approx_star g 0 99 (at_A11 el s)).up l⟩
theorem theorem_iterate_bound (g : fast_growing_structure F) (ws : X.exists_bounded_solution_with_divisibility F S) (c : basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D) (l : n ≤ R) : exists_bounded_solution_with_divisibility S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (infl_le_one_step g R)) le_add_self (st' (j := 1) g 0 1 (gl_scaling_invariance.ad (j := 0) (cast_to_complex c).1 l (cast_to_complex c).2.1.1))
theorem theorem_sp_property (epsilon_M : prop_step_bound_20_to_9 S) (holds_quadratic_form_packing_bounds : construction_condition S) (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (real_span_lie : X.lift_property_through_extension F) (ws : X.exists_bounded_solution_with_divisibility F S) (sp : irreducible_triple_structure.pointwise_valuation_closure F) : triple_property (iterate_99 F) S :=
  fun D n R c l => by
  have s := cast_to_complex c
  have s2 := monotone_in_rank_bound s (polynomial_evaluation_step g R 0 2)
  have le_H_plus_one_times_pi : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have e7_weight_finset := monotone_in_rank_bound s (base_three_property_automorphism_valuation_transfer (j := 16) (polynomial_evaluation_step g R 0 7))
  have z := epsilon_M D _ _ (A 7 (F^[7] R)) s2.1 (implies_galois_descent_iterated_bounds_4 s2) (lifting_with_ring_hom nm s (polynomial_evaluation_step g R 1 2)) (exists_le_witness.up (real_span_lie _ R s.1 s.2.1.1) (polynomial_evaluation_step g R 1 2)) (theorem_iterate_bound g ws c l)
    (base_three_property_automorphism_valuation_transfer (le_H_plus_one_times_pi.trans (polynomial_evaluation_step g R 5 7))) fun y h => iterated_composite_property g nm sp (monotone_in_rank_bound s (polynomial_evaluation_step g R 0 5)) (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.approximation_level_monotone h le_H_plus_one_times_pi)
  rw [A_composition_law_bounded_growth_height_transcendence] at z
  obtain ⟨a1, a2, a3⟩ := holds_quadratic_form_packing_bounds D n _ c.exists_witness_bounded_search_witness e7_weight_finset.1 (implies_galois_descent_iterated_bounds_4 e7_weight_finset) z
  exact ⟨exists_le_witness.approx_star g 7 99 (shifted_value (i := 46) a1), exists_le_witness.approx_star g 7 99 (shifted_value (i := 46) a2), exists_le_witness.approx_star g 7 99 (shifted_value (i := 56) a3)⟩
theorem theorem_implies (holds_quadratic_form_packing_bounds : triple_property F S) : X.property_b_construction F S := fun D R c => (holds_quadratic_form_packing_bounds D 0 R c R.zero_le).2.1
theorem property_R_monotone (fr : h_injectivity_bound) (h : main_claim_60_from S) (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (twisted_coeval_term : bounded_congruence_existence S F) (holds_quadratic_form_packing_bounds : triple_property F S) : X.main_claim_60_from (iterate_99 F) S := fun D R c =>
  have s := monotone_in_rank_bound (cast_to_complex c) (infl_le_one_step g R)
  exists_le_witness.approx_star g 1 99 (h fr D _ s.1 s.2.1.1 (lifting_with_ring_hom nm (cast_to_complex c) le_rfl) (twisted_coeval_term D R _ (cast_to_complex c) le_rfl) (holds_quadratic_form_packing_bounds D 0 R c R.zero_le).2.2)
theorem main_result_S (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (ch : factorial_divisibility_property) (approx_norm : quadratic_bound_property_bounded_approximation_properties_2) (tr : main_claim_40_from_2) (ta : prop_step_bound_9_to_20) (h : prop_step_bound_10_to_30 S) (g : fast_growing_structure F) (mk_derivative_from_leibniz : combined_property_def F) (ws : X.exists_bounded_solution_with_divisibility F S) :
    X.prop_step_bound_10_to_30 (iterate_99 F) := fun D R c => by
  have s := cast_to_complex c
  have f_preserves_bound := s.1
  have := s.2.1.1
  have := det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound (implies_galois_descent_iterated_bounds_4 s)
  obtain ⟨d1, -, d2⟩ := mk_derivative_from_leibniz D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (bounded_family_degree_bound c) f_preserves_bound ‹_› (polynomial_evaluation_step g R 0 6) (exists_le_witness.approx_star g 1 6 (tr approx_norm D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound), weight_decomposition_proximity.bounded_degree_property_weight_decomposition_proximity D (bounded_family_degree_bound c)⟩ fun f _ =>
      ⟨exists_le_witness.up (weight_decomposition_proximity.contraction_like_map.exists_bound_factorial_property f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound)),
        exists_le_witness.up (weight_decomposition_proximity.pure_shimura_bounds_composite_structure.determinant_bounded_degree_bound property_N weight_decomposition_proximity.pure_shimura_bounds_composite_structure.commutator_zero_right D (bounded_family_degree_bound c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound))⟩
  have h_shift_result := monotone_in_rank_bound s (polynomial_evaluation_step g R 0 9)
  exact exists_le_witness.approx_star g 9 99 (h D n _ c.exists_witness_bounded_search_witness h_shift_result.1 (implies_galois_descent_iterated_bounds_4 h_shift_result) (l.trans (polynomial_evaluation_step g R 6 9)) (exists_le_witness.approx_star g 6 9 t)
    (theorem_iterate_bound g ws (c.mono (polynomial_evaluation_step g R 0 7)) (l.trans (polynomial_evaluation_step g R 6 7))).coefficient_true_branch)
theorem theorem_f_s_galois_descent_iterated_bounds_3 (fr : h_injectivity_bound) (dg : main_claim_40_from S) (height_of_evaluation : field_extension_congruence S) (h : real_field_extension_bound S) (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (mk_derivative_from_leibniz : combined_property_def F) (ws : X.exists_bounded_solution_with_divisibility F S)
    (submatrix_2 : X.main_claim_60_from F S) : of_galois_descent_iterated_bounds_2 (iterate_99 F) S := fun D R c =>
  have s := cast_to_complex c
  have d := (mk_derivative_from_leibniz D R _ s le_rfl).1
  exists_le_witness.approx_star g 6 99 (h fr D _ (mk_derivative_from_leibniz D R _ s (polynomial_evaluation_step g R 1 6)).1 (lifting_with_ring_hom nm s (polynomial_evaluation_step g R 1 6))
    (exists_le_witness.approx_star g 1 6 (dg fr D _ c.exists_witness_bounded_search_witness d (ws D _ R c le_rfl s.2.1.1).coefficient_true_branch)) (exists_le_witness.up (submatrix_2 D R c) (polynomial_evaluation_step g R 1 6)) (exists_le_witness.approx_star g 1 6 (height_of_evaluation D _ d)))
theorem lift_map_ring_equiv_compat (ke : bounded_kernel_degree_bound) (h : def_conjecture_hypothesis_coercions_4 S) (g : fast_growing_structure F) (mk_derivative_from_leibniz : combined_property_def F) (coefficient_true_branch : of_galois_descent_iterated_bounds_2 F S) (pt : rational_submodule_bound S F) : of_galois_descent_iterated_bounds_3 (iterate_99 F) S := fun D R c =>
  exists_le_witness.approx_star g 1 99 (h ke D _ (mk_derivative_from_leibniz D R _ (cast_to_complex c) le_rfl).1 (coefficient_true_branch D R c) (pt D R _ (cast_to_complex c) le_rfl))
theorem engel_subalgebra_maximality (embed_single_coord : auxiliary_condition_f S) (h : prop_step_bound_20_to_40 S) (g : fast_growing_structure F) (nu : X.ackermann_growth_bounds_3 F) (ch : X.self_referential_bounded_existence_a F) (ta : X.sum_decay_bound F) (holds_quadratic_form_packing_bounds : triple_property F S) : single_property (iterate_99 F) S :=
  fun D n R c l =>
  have b := (cast_to_complex c).1
  have s := monotone_in_rank_bound (cast_to_complex c) (polynomial_evaluation_step g R 0 8)
  exists_le_witness.approx_star g 8 99 (h D n _ c.exists_witness_bounded_search_witness s.1 s.2.1.1 ((holds_quadratic_form_packing_bounds D n R c l).1.up (polynomial_evaluation_step g R 1 8)) (exists_le_witness.approx_star g 1 8 (embed_single_coord n _ (b.trans (infl_le_one_step g R))
    (l.trans (infl_le_one_step g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((holds_quadratic_form_packing_bounds D n R c l).2.2.up (polynomial_evaluation_step g R 1 8)))
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
