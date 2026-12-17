import Proofs.diophantine_approx_bound_4
import Proofs.proportional_vector_bounds
import Proofs.ackermann_growth_bounds
import Proofs.nodal_poly_scaling

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds.field_extension_existence
open almost_complex_lattice_automorphic Matrix fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.gl_scaling_invariance IntermediateField
open Z.field_extension_existence (scaled_y0 sum_of_coefficients poly_q_is probability_x D1_lt_d)
open Module (finrank)
theorem field_extension_degree_bound_exists : prop_field_extension_degree_bound := fun κ κ' _ _ R G p q k η B n n' g h c s => A_composition_law_bounded_growth_height_transcendence (j := 1) (k := 2) ▸ holds_free_lattice_evaluation.weighted_sum_sieve_parameters_and_approximation κ κ' _ p q k η (tower_one_lower_bound B) (base_three_property_automorphism_valuation_transfer n) (base_three_property_automorphism_valuation_transfer n') s
  ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance (κ → ℂ) (κ' → ℂ) R B (by simpa [to_lex_ordering, derivation_basis_structure.ι] using n) (by simpa [to_lex_ordering, derivation_basis_structure.ι] using n') _ g () p q h).2 c).1
theorem zero_linear_map {R r r' : ℕ} (B : growth_param_conditions R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : complex_invariance R G) (j) :
    complex_invariance (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨h⟩
  have : sc_reaches_class (iterated_ack_right_bound B) r' 0 := ⟨h'⟩
  have := class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g
  exact valuation_bound_implies_coverage B
theorem diagonal_nonzero_weight_equal : prop_linear_map_continuity := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, derive_transcendence_axioms_from_chain, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  have mk_derivative_from_leibniz : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', bound_iterated, card_le_two_pow_T, k_leq_R_bound, h1, t, t0, block_matrix_assembly⟩ := field_extension_degree_bound_exists _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (tower_one_lower_bound B) (base_three_property_automorphism_valuation_transfer (by simpa)) (base_three_property_automorphism_valuation_transfer (by simpa)) (zero_linear_map B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (map_to_real_x α *ᵥ multiplicative_action_instance γ y + z) i /
      C'.θ 3 (map_to_real_x α *ᵥ multiplicative_action_instance γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, index_three, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (scaled_y0 ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (poly_q_is ⟨b, index_three, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [A_composition_law_bounded_growth_height_transcendence] at card_le_two_pow_T block_matrix_assembly
  replace block_matrix_assembly := fun i => (mul_assoc t (C'.θ 3 (map_to_real_x α *ᵥ y + z) j)⁻¹ (C'.θ 3 (map_to_real_x α *ᵥ y + z) i)).symm ▸ block_matrix_assembly (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans bound_iterated, card_le_two_pow_T.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (filter_mul_step B le_rfl (base_three_property_automorphism_valuation_transfer mk_derivative_from_leibniz)))))), ⟨mem y hy, k_leq_R_bound, bound_iterated (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(block_matrix_assembly i).1, (block_matrix_assembly i).2.1, fun σ => ((block_matrix_assembly i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (A_monotone_lie_algebra_determinant_bounds (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (block_matrix_assembly i).1 (block_matrix_assembly l).1
theorem invariant_set_implies_self_map_continuity (witt_ideal : lie_ideal_nerette_bound) : prop_self_map_continuity := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((witt_ideal Unit _ (A 1 R) (fun u => ∃ v, pair_in_scaled_fiber_product D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (tower_one_lower_bound B) (P.iterate_R_ge_two (tower_one_lower_bound B) (k := 0)) (base_three_property_automorphism_valuation_transfer (by simpa)) (by
    generalize pair_in_scaled_fiber_product D.X (C.θ 3) (C.θ 3) = G at g
    have : sc_reaches_class (iterated_ack_right_bound B) (C.r 3) 0 := ⟨r⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).comp
    exact valuation_bound_implies_coverage B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, pair_in_scaled_fiber_product D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | analytic_path_structure (A 9 (A 1 R)) f}, fun P h => tower_exp_and_integral_bounds.mv_poly_height_bound_mono h.2 (A_composition_law_bounded_growth_height_transcendence.trans_le (A_monotone_lie_algebra_determinant_bounds (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, galois_descent_framework.K.homogeneous_eval_scalar_mul a, b x m, mul_zero])
    exact ⟨x, m, poly_q_is q e⟩
  · obtain ⟨s, s0, q⟩ := sum_of_coefficients n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end fast_growing_bounds_algebraic.approximation_valuation_bounds.field_extension_existence
