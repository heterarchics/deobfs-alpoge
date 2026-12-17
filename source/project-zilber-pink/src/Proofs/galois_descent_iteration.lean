import Proofs.fast_growing_bounds
import Proofs.galois_descent_iterated_bounds
import Proofs.bounded_approximation_periodization
import Proofs.bounded_conjugation_bounds
import Proofs.spectral_torsion_integrality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance bounded_approximation_properties_2 Matrix
open J (infl_le_one_step)
section
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def bounded_existence_property_galois_descent_iterated_bounds : Prop := ∀ D D' R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → exists_le_witness (F R') (indexed_implication_via_conjunction D D' n j)
def uniqueness_property : Prop := ∀ D U R, basis_existence_decomposition.good_subspace_with_prime_rank R D U → exists_le_witness (F R) (two_pair_approximation S D U)
def pairwise_function_property : Prop := ∀ D D' U U' f R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → basis_existence_decomposition.good_subspace_with_prime_rank R D U → basis_existence_decomposition.good_subspace_with_prime_rank R D' U' → f ≤ R → exists_le_witness (F R) (four_tuple_approximation S D D' U U' f)
def combined_relation_property : Prop := ∀ D D' U U' R, basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D → basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D' → basis_existence_decomposition.good_subspace_with_prime_rank R D U → basis_existence_decomposition.good_subspace_with_prime_rank R D' U' → exists_le_witness (F R) (decompose_multi_conjunction_implication S D D' U U')
end
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
theorem bound_qa_le_j_negation_vector_bounds_3 {U} (h : basis_existence_decomposition.good_subspace_with_prime_rank R D U) : bounded_integral_element_bounded_integrality D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem uniqueness_of_iterated_f (ad_orthogonality : X.auxiliary_condition_e) (h : main_theorem_statement_lie_algebra_determinant_bounds S) (g : fast_growing_structure F) (i : X.X_definition F S) : uniqueness_property (iterate_99 F) S := fun D U R s =>
  exists_le_witness.approx_star g 1 99 (h D U _ (ad_orthogonality _ ((bound_qa_le_j_negation_vector_bounds_3 s).1.trans (infl_le_one_step g R))) (i D U R s))
theorem pairwise_property_of_iterated_f (ad_orthogonality : X.auxiliary_condition_e) (h : bounded_approximation_existence_lie_algebra_determinant_bounds S) (g : fast_growing_structure F) (i : X.X_definition F S) (mk_derivative_from_leibniz : combined_property_def F) : pairwise_function_property (iterate_99 F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := mk_derivative_from_leibniz D R _ (cast_to_complex c) le_rfl
  obtain ⟨c₀, PP, ⟨-, gamma_existence_2⟩, -, monomial_inverse_map⟩ := d.red
  exact exists_le_witness.approx_star g 1 99 (h D D' U U' f _ (ad_orthogonality _ d.tower_one_lower_bound) (i D U R s) ⟨c.exists_witness_bounded_search_witness, d.submatrix_2, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := gamma_existence_2 x m; ⟨γ, a, fun U N o n => (transfer_structure_congruence.bounded_approximation_properties.bounded_integer_matrix_existence_bounded_approximation_properties_3 (monomial_inverse_map P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (infl_le_one_step g R)))
theorem combined_property_of_iterated_f (h : proportional_to_algebraic S) (g : fast_growing_structure F) (co : bounded_existence_property_galois_descent_iterated_bounds F) (en : single_property F S) (is : of_galois_descent_iterated_bounds_3 F S) (pl : pairwise_function_property F S) : combined_relation_property (iterate_99 F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨c_i_in_E, _, en⟩ : exists_le_witness (F^[2] R) _ := en D n _ (c.mono (infl_le_one_step g R)) l
  obtain ⟨nat_seq_to_real_seq, _, is⟩ := exists_le_witness.up (is D R c) (polynomial_evaluation_step g R 1 2)
  have : n ≤ F^[2] R := l.trans (polynomial_evaluation_step g R 1 2)
  have f_preserves_bound : growth_param_conditions (F^[2] R) := (cast_to_complex c).1.trans (polynomial_evaluation_step g R 0 2)
  have m := polynomial_evaluation_step g R 0 3
  exact exists_le_witness.approx_star g 4 99 (h D U D' U' _ n c_i_in_E nat_seq_to_real_seq (f_preserves_bound.trans (polynomial_evaluation_step g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply mu f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound))))
theorem iterated_f_main_conclusion (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (h : decomposition_height_bound S) (g : fast_growing_structure F) (em : decomposition_existence_statement F) (at_5 : basis_existence_decomposition.separable_element F) (mk_derivative_from_leibniz : combined_property_def F) (hm : approximation_valuation_bounds.matrix_entry_bound_diophantine_approximation_bounds_7 F S)
    (coefficient_true_branch : of_galois_descent_iterated_bounds_2 F S) (r1 : uniqueness_property F S) (pa : combined_relation_property F S) : X.definition_coefficient_bounds_4 (iterate_99 F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := polynomial_evaluation_step g R 1 2
  have m' := polynomial_evaluation_step g R 1 3
  have f_preserves_bound : growth_param_conditions (F^[2] R) := s.1.trans (polynomial_evaluation_step g R 0 2)
  refine exists_le_witness.approx_star g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | basis_existence_decomposition.good_subspace_with_prime_rank (F^[3] R) (E j) W}) f_preserves_bound (polynomial_evaluation_step g R 2 4)
    (s.2.1.1.trans (polynomial_evaluation_step g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, a_le_t_minus_invR_times_J_with_Q⟩ := a j
  have d := mk_derivative_from_leibniz _ _ _ (cast_to_complex c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.exists_witness_bounded_search_witness, a_le_t_minus_invR_times_J_with_Q, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (monotone_in_rank_bound s (infl_le_one_step g R)) (cast_to_complex c) a2 a1, coefficient_true_branch _ _ c⟩,
    basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (le_H_plus_one_times_pi _ U₀ _ (L.strong_implies_weak_condition ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.toR_mem_span_toR.2 fun φ => L.qlinear_map_matrix_vecMul_commute φ (α j) D.y₀ ▸ a_le_t_minus_invR_times_J_with_Q _⟩)).1
    exact ((at_5 _ _ U₀ U₀ ⟨(cast_to_complex c).1, (cast_to_complex c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ tower_exp_and_integral_bounds.alpha_k_is_integer ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (f_preserves_bound.trans (polynomial_evaluation_step g R 2 3)))⟩), (lie_adjugation_intertwining.R.diagonal_matrix_map (((lv _ 3).1 γ).1 q).1 u.exists_witness_bounded_search_witness o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (int_vec_to_rat γ).mulVecLin (Function.LeftInverse.injective (g := (int_vec_to_rat γ⁻¹).mulVec) (lie_adjugation_intertwining.R.is_unit_inverse γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem iterated_f_final_property (p : diophantine_valuation_approximation.arith_frob_at_existence) (r : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (ad_orthogonality : X.auxiliary_condition_e) (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (h : X.definition_coefficient_bounds_4 F S) : X.power_of_p_decomposition (iterate_99 F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (infl_le_one_step g R)
  have f_preserves_bound := s.1
  have := s.2.1.1
  refine ⟨exists_le_witness.up (h D R s) (polynomial_evaluation_step g R 1 99), exists_le_witness.approx_star g 1 99 (E.algebraic_integer_discriminant_bounds.exists_bound_with_zeta_condition b S D k.ζ), exists_le_witness.approx_star g 1 99 (E.algebraic_integer_discriminant_bounds.prime_adic_completion_result b S D k.r),
    exists_le_witness.approx_star g 0 99 (valuation_integrality_spectral.exists_bound_combined_hypotheses f_preserves_bound (ad_orthogonality R f_preserves_bound).2.1 p (ad_orthogonality R f_preserves_bound).2.2 r), exists_le_witness.up (valuation_integrality_spectral.bounded_coefficient_existence_general_finite_type valuation_integrality_spectral.matrix_approximation_property_unconditional (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
