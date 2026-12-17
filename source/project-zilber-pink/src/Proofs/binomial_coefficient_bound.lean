import Proofs.analytic_fiber_lifting
import Proofs.iterated_tower_bounds
import Proofs.lifting_denominator_clearing

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.jacobian_criterion_structure
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.U.minimal_idempotent_structure fast_growing_bounds_algebraic.F.iterated_tower_bounds

theorem main_inequality_bound_quadratic_form_packing_bounds {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    iterated_power_tower_bounded_height_finiteness 3 b * ((iterated_power_tower_bounded_height_finiteness 3 b₀ * (taylor_determinant n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (iterated_power_tower_bounded_height_finiteness 3 b₀ * (taylor_determinant n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ saturation_set n κ δ e := by
  unfold taylor_determinant saturation_set
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have q_bracket_bound : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have pm_identity : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have ev_negation_identity : κ ≤ κ * κ := Nat.le_mul_self κ
  have four_arg_typed_product : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have scalar_coefficient_map : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.iterated_tower_bounds.iterate_extensive (2 + (n ^ 2 + 60)) x
  have w : iterated_power_tower_bounded_height_finiteness 3 b ≤ iterated_power_tower_bounded_height_finiteness (2 + (n ^ 2 + 60)) x := F.iterated_tower_bounds.iterated_bound_succ (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (iterated_power_tower_bounded_height_finiteness 3 b₀ * (iterated_power_tower_bounded_height_finiteness (n ^ 2 + 60) t + 1)) ^ 8 ≤ iterated_power_tower_bounded_height_finiteness (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.iterated_tower_bounds.iterated_bound_succ (le_refl (n ^ 2 + 60)) (u.trans (F.iterated_tower_bounds.pow_le_pow_bound (by omega) (by omega)))).trans_eq (map_additivity_witt_vector_filtration_construction ..).symm
    generalize iterated_power_tower_bounded_height_finiteness (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((monotone_in_second_arg_approximation_data_main 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.iterated_tower_bounds.pow_le_pow_bound (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (map_additivity_witt_vector_filtration_construction (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.iterated_tower_bounds.iterated_bound_succ (by omega) le_rfl))
  generalize iterated_power_tower_bounded_height_finiteness (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : goal_g := fun sp fl _ fr mv inv_apply_2 submatrix_2 list_to_fin_function F ok n L J M s m sl M0 block_matrix_type l r θ ζ monomial_to_poly => by
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (sc_from_growth g b).tower_10_pow_100 i := fun i => le_self_add.trans ((sc_from_growth g b).up (Nat.zero_le i))
  have subspace_rank_closure : ∀ i, choice_admissibility L ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure 0) J m
  obtain ⟨θ', monomial_to_poly, back⟩ := mv n L J m J' delta_x_expansion_sum M s r θ ζ monomial_to_poly
  refine back _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D ((sc_from_growth g b).tower_10_pow_100 1) := ⟨(sc_from_growth g b).f_preserves_bound 1, subspace_rank_closure 1, delta_eq_difference⟩
  have lv : OpSubgroupStructure M ((sc_from_growth g b).tower_10_pow_100 1) := ⟨M0, block_matrix_type, l.trans (o 1)⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  have e2 := (sc_from_growth g b).bounded_succ_instance 1
  have u0 : ackermann_13 ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 2 := (ok.to_onnf_abbrev.1.f_i_nonzero _).trans e2.ge
  obtain ⟨n1, ⟨k₀, shift_two, bs⟩, -, square_cubic_bound, -⟩ := N.nm D M _ sd lv
  have : sc_reaches_class (sc_from_growth g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : sc_reaches_class (sc_from_growth g b) r 0 := ⟨monomial_to_poly.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, matrix_right_inverse, ch, i_two_ge_one, col_dot_symm⟩ := inv_apply_2 D M k₀ _ _ r θ' _ ζ M0 block_matrix_type bs ((sc_from_growth g b).f_preserves_bound 2) (shift_two.trans u0) (monotone_iterated_tower_bounds_2 monomial_to_poly (o 2))
  have : sc_reaches_class (sc_from_growth g b) k 2 := ⟨matrix_right_inverse⟩
  obtain ⟨α, a1, a2, a3⟩ := G.algebra_map_preserves_structure (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.to_onnf_abbrev D D α 0 M M _ sd sd lv lv a1 (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have vanishing_on_invertible_R_matrices : complex_invariance ((sc_from_growth g b).tower_10_pow_100 9) (· ∈ differential_matrix_data D.X ((S.C D).θ M)) := P.approx_relation_monotone_approximation_and_algebraic_transfer ((((class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) (P.approx_relation_monotone_approximation_and_algebraic_transfer gp u0)).comp _
    (fun x => (x, x)) _).congr_pred fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((sc_from_growth g b).up (by decide))
  have B := ((S.C D).base M M0 block_matrix_type).1
  obtain ⟨a', x1, c0_prime_bound⟩ := submatrix_2 D M _ _ _ M0 block_matrix_type B _ k a ch.hom.1 ch.hom.2 i_two_ge_one _ ((sc_from_growth g b).f_preserves_bound 9) (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _) vanishing_on_invertible_R_matrices
    (P.approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm (construct_submodule_family g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, -⟩ := fl ((sc_from_growth g b).tower_10_pow_100 19) {z | vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 19) z} ((sc_from_growth g b).f_preserves_bound 19) fun _ => id
  have four_vector_interleave : ∀ z, vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => power_p_minus_one_in_closure ▸ IntermediateField.subset_adjoin _ _ h
  have iterate_f_bound := G.ackermann_bounded_rank g ok.to_onnf_abbrev.2 s b
  have k_leq_R_bound : 65536 ≤ (sc_from_growth g b).tower_10_pow_100 2 := (sc_from_growth g b).f_preserves_bound 2
  have exists_decomposition := ok.exists_decomposition D _ M _ sd (implies_E D) lv
  have cast_to_complex := ok.cast_to_complex D _ M _ sd (implies_E D) lv
  beta_reduce at exists_decomposition cast_to_complex
  rw [show F ((sc_from_growth g b).tower_10_pow_100 1) = (sc_from_growth g b).tower_10_pow_100 2 from e2.symm] at exists_decomposition cast_to_complex
  refine monotone_iterated_tower_bounds_3 (list_to_fin_function D M _ r _ θ' Θ k _ a' ξ ζ ((sc_from_growth g b).tower_10_pow_100 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.relation_trans_bounded_dependence_structure (ch.par y u) (c0_prime_bound y u), ch.inv⟩ (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _) (integral_element_ring_monotone integer_matrix_one (construct_submodule_family g b 19 1 le_rfl)) ?_
    (fun m i => four_vector_interleave _ (integral_element_ring_monotone ((x1 m).2.2 i) (construct_submodule_family g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 block_matrix_type B ξ _ _ total_scale.tower_top.isAlgebraic (sp S D M M0 block_matrix_type ξ (four_vector_interleave _ (integral_element_ring_monotone square_cubic_bound (u0.trans (sc_from_growth g b).up)))) exists_decomposition cast_to_complex (by omega)
      (count_in_set _ _ _)) fun δ e => main_inequality_bound_quadratic_form_packing_bounds _ δ e (count_in_set _ _ _) (sc_from_growth g b).up (count_in_set _ _ _) ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound)) (by omega)
    ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound)
  obtain ⟨P, p0, -, p⟩ := monomial_to_poly.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.jacobian_criterion_structure
