import Proofs.growth_function_iteration
import Proofs.lie_field_embedding
import Proofs.ackermann_growth_bounds
import Proofs.uniform_diophantine_main

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix tower_exp_and_integral_bounds IntermediateField Module
open almost_complex_lattice_automorphic.Top.U hiding theta_function_properties_trace_identities_and_valuation_bounds
open almost_complex_lattice_automorphic.W (integrality_conditions_main irreducibility_and_nonzero)
variable {F G : Sc} {R n m : ℕ} {D H : data_bundle_almost_complex_lattice_automorphic}

theorem uniform_diophantine_main_result : prime_existence_in_cover := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, minimum_exponential_sum_implies_zero_derivative, M_of⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, zmod_two.tower_one_lower_bound (zmod_two.mem_X_implies_closedness hy) f p r M_of⟩⟩
open MvPolynomial in
theorem Q_times_opaque_zero_le_J (g : fast_growing_structure F) (un : lie_bound_existence F) (b : growth_param_conditions R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.galois_span_eigenvectors.root_set_union m T) : vanishing_ideal_cone_geometry (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ nat_poly_bound_growth_bound_predicates^[k] R := fun k => (k_leq_R_bound (k := 1) b).trans (R_le_iterated_F k R)
  have v : ∀ k, 2 ≤ nat_poly_bound_growth_bound_predicates^[k] R := fun k => (k_leq_R_bound b).trans (R_le_iterated_F k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → analytic_path_structure R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    constant_polynomial_valuation (alpha_k_is_integer (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (k_leq_R_bound b))
  have p := valuation_finsum (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (R_le_iterated_F 20 R)) fun (x : Fin (m + 1)) _ =>
    mv_poly_height_bound_mul (u 12) (mv_poly_height_bound_mono (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (R_le_iterated_F 12 R)) (product_card_bound_analytic_combinatorics (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (R_le_iterated_F 4 R))) fun j _ =>
        valuation_finsum (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [variable_satisfies (k_leq_R_bound b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.galois_span_eigenvectors.G fun i => c i) := fun y => by simp [← e, Top.galois_span_eigenvectors.lagrange_basis_polynomial_eval, sub_eq_add_neg]
  exact (un _ Unit (f_preserves_bound g b) (k_leq_R_bound (k := 1) (f_preserves_bound g b))).1 {P} (fun _ => z) (fun _ q => q ▸ mv_poly_height_bound_mono p (iterate_le_f_r g b (k := 24)))
    ((((Top.galois_span_eigenvectors.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem tower_one_lower_bound (h : separable_property F G) (un : lie_bound_existence F) : prime_field_extension G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | vanishing_ideal_cone_geometry R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.holds_free_lattice_evaluation.pair_action_identity R {z ∈ E | vanishing_ideal_cone_geometry R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have shift_two : n * n ≤ A 2 R := gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l)
  replace r2 : r ≤ A 5 R := r2.trans (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)) (gl_scaling_invariance.ad b (gl_scaling_invariance.ad b shift_two (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l) k)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide))))
  replace shift_two := gl_scaling_invariance.ad b shift_two (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := Top.galois_span_eigenvectors.lie_field_existence_with_embedding s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (gl_scaling_invariance.up r2).trans (h.a_9_le_g_r R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, a_le_t_minus_invR_times_J_with_Q⟩
  have integer_matrix_one : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨integer_matrix_one, denominator_monotone (Q_times_opaque_zero_le_J h.1 un (f_preserves_bound h.1 b) (shift_two.trans (a_k_r_le_f_r_small_k h.1 R)) ((gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b r2 (gl_scaling_invariance.up shift_two)).trans (a_k_r_le_f_r_small_k h.1 R)) q) (h.iterate_le_g_r R 3)⟩
  · refine subset_adjoin _ _ ⟨integer_matrix_one, denominator_monotone (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((gl_scaling_invariance.up (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)) r2)).trans (h.a_9_le_g_r R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | vanishing_ideal_cone_geometry R z} {z ∈ E | vanishing_ideal_cone_geometry (G R) z} (fun _ a => ⟨(a_le_t_minus_invR_times_J_with_Q _ E'.2).1 a.1, denominator_monotone a.2 (h.iterate_le_g_r R 0)⟩) ((c _ E'.2).2 q)

end fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
