import Proofs.fibonacci_growth_bounds
import Proofs.ideal_coprime_transfer

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q (set_closed_under_mul_representation_galois_scaled_hom)
open almost_complex_lattice_automorphic.LT.A (B)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat embedding_mul_vec spectral_sl2_analytic)
open almost_complex_lattice_automorphic.matrix_degree_bounded (good_submodule_condition le_pow_base_bound)
open almost_complex_lattice_automorphic.Top.special_element_embedding (mulvec_injective_trivial_kernel)
variable {Φ : ℕ → ℕ} {S : zeta_measure_structure}
theorem ramsey_exists_extension (term_soudpy : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation Φ) {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality D R) :
    ∃ E, is_idempotent_adjoint_compatible D E ∧ (∀ x, def_null_condition D x ↔ E *ᵥ x = x) ∧ fast_growing_bounds_algebraic.M.positive_dot_set (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, i_e_anticommutation⟩ := galois_descent_framework.adjoint_action_invariant_subspace.ex D
  obtain ⟨sq, idempotent_commutes_with_a, -⟩ := galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion D e i_e_anticommutation
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have e_map_i_idempotent : ∀ y, r e *ᵥ unit_conjugate y = unit_conjugate (e *ᵥ y) := fun y => (mat_vec_mul_commutes_real_embedding e y).symm
  replace idempotent_commutes_with_a : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := idempotent_commutes_with_a
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, ad_subtractive_simultaneous_diagonalization_lie, (idempotent_commutes_with_a x).1, (idempotent_commutes_with_a x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.ab_bindall fun i => fast_growing_bounds_algebraic.M.ab_bindall fun j => fast_growing_bounds_algebraic.M.dense_algebraic_membership ((term_soudpy D R e s i_e_anticommutation).1 i j)) fun p v _ h i j =>
      sub_mem (identity_matrix_entry_in_subring v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => ad_trivial_kernel D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← i_e_anticommutation.1 y t, ← e_map_i_idempotent, ← (idempotent_commutes_with_a _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (idempotent_commutes_with_a x).2, ← mulVec_mulVec, show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [unit_conjugate, q], e_map_i_idempotent, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (h y t))) (i_e_anticommutation.2 _).1
theorem opaque_main_result_2 (g : fast_growing_bounds_algebraic.fast_growing_structure Φ) (pc : transfer_structure_congruence.expressible_by_small_circuit) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (matrix_entry_bound_conjTranspose : transfer_structure_congruence.pair_zmod_function_space) (nat_literal_bound : basis_diagonalization) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime Φ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry Φ S) (term_soudpy : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation Φ)
    (combined_gauge_map : fast_growing_bounds_algebraic.M.adjoin_closure_property Φ) (sub : fast_growing_bounds_algebraic.M.universal_U_decomposition Φ) (rc : fast_growing_bounds_algebraic.M.one_implies_main_property Φ S) (main_implication_chain_B_conclusion : fast_growing_bounds_algebraic.M.one_implies_property Φ S) : fast_growing_bounds_algebraic.M.auxiliary_predicate_property (fast_growing_bounds_algebraic.iterate_99 Φ) S := by
  rintro D C c 𝔱 R - f_preserves_bound
  have ch := g.prod_pow_units f_preserves_bound.1.1
  have nR : D.n ≤ R := f_preserves_bound.1.2.1.1
  have b := f_preserves_bound.2.1
  obtain ⟨d, d1, d0, G⟩ := combined_gauge_map D c 𝔱 R f_preserves_bound
  obtain ⟨E, ce, kl, shift_odd_indexed_linear_map⟩ := ramsey_exists_extension term_soudpy f_preserves_bound.1
  choose D₁ h_analytic_decomp φ z l s _ using fun U : {U // good_submodule_condition c 𝔱 U} => sub D c 𝔱 R f_preserves_bound U U.2
  have mk := fast_growing_bounds_algebraic.M.ab_bindall fun U => fast_growing_bounds_algebraic.M.ab_monotone_implication (derive_transcendence_axioms_from_chain.of_lb_and (Φ (Φ R))) (fun p v _ h σ t =>
    (A_factorial_bound (D₁ U) _ 3 (Φ R) (s U).1 fast_growing_bounds_algebraic.M.compatible_structure_from_base (nat_literal_bound _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : parabolic_automorphism_structure D.L (1 : sq_matrix D.n ℚ) ∧ ∀ a, spectral_sl2_analytic D c a → le_pow_base_bound 1 *ᵥ LT.A.le_pow_base_bound a = LT.A.le_pow_base_bound a := ⟨fun x => by simp, fun a _ => by rw [one_integral_extension_automorphism, one_mulVec]⟩
  have a := fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection mk shift_odd_indexed_linear_map) (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_coprime_condition d0) (fast_growing_bounds_algebraic.M.dense_coprime_condition three_pos))
  refine ⟨⟨fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_intersection a (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.constant_positive_in_set g (Φ R) D.n d0))) (fast_growing_bounds_algebraic.M.ab_bindall fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, shift_odd_indexed_linear_map⟩, dp, _⟩, al⟩, h⟩ M matrix_M_is_positive σ u F m => component_x hp b G dp m ce kl shift_odd_indexed_linear_map o.1 o.2 (mul_pos matrix_M_is_positive.1 d0) fun U t => ?_) (by omega),
    fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_index_pi fun U => (r U).2) (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation (Φ (Φ R)))) (fast_growing_bounds_algebraic.M.prime_predicate_of a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, shift_odd_indexed_linear_map⟩, dp, two_pow_le_ack_three⟩ M j countable_mv_polynomial => ?_) (by omega)⟩,
    fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_index_pi fun U => main_implication_chain_B_conclusion _ _ _ _ (l U).one.1 rfl (s U)) (fast_growing_bounds_algebraic.M.prime_predicate_of a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => monomial_to_poly hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m (by simpa using ⟨matrix_M_is_positive.1, d0⟩), h _ _ (monotone_nat_index hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (mulvec_injective_trivial_kernel (l ⟨U, t⟩).p_lifts_to_ring.2.1))) (set_closed_under_mul_representation_galois_scaled_hom matrix_M_is_positive al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using countable_mv_polynomial))) d0
    have triangular_action_conditions := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => component_x hp b G dp m ce kl shift_odd_indexed_linear_map o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      component_x hp b G dp m ce kl shift_odd_indexed_linear_map ty.1.choose_spec.2.1.1 (fun _ => galois_descent hp two_pow_le_ack_three b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m triangular_action_conditions, (h ⟨U, t⟩ _ j (countable_mv_polynomial.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := lift_zmod_equidistribution_approximation (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m triangular_action_conditions, (h ⟨U, t⟩ _ j (countable_mv_polynomial.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
