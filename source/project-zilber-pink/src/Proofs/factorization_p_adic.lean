import Proofs.block_triangular_units
import Proofs.bounded_field_degree_2
import Proofs.frobenius_lift_compatibility
import Proofs.commutator_conjugation_properties
import Proofs.galois_module_integrality
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
section
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : sq_matrix n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {b h h' : sq_matrix e.s.N e.K}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}
omit [Fact p.Prime] in
theorem factorization_existence_from_p_adic_conditions (good : main_p_adic_condition) (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (red : equivalence_relation_and_approximation) (coherence_axiom_holds : strong_equivalence_and_integral_property) (property_one_from_group_and_function : frobenius_power_compatibility) (p_adic_norm_bound : delta_existence_property_p_adic_valuation_galois_2) (p_adic_solution_uniqueness_implies_norm_bound : property_p13_main) (monomial_sum_is_homogeneous : property_p1_main) : factorization_existence_p_adic_valuation_galois_2_3 :=
    fun D C g ite_choice => by
  obtain ⟨cG, hG, good⟩ := good g.toapprox_condition_A
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  obtain ⟨main_result_step_three, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, p_adic_norm_bound⟩ := p_adic_norm_bound D C g ite_choice
  obtain ⟨main_result_final, -, p_adic_solution_uniqueness_implies_norm_bound⟩ := p_adic_solution_uniqueness_implies_norm_bound D C g ite_choice
  obtain ⟨main_classification_result, -, monomial_sum_is_homogeneous⟩ := monomial_sum_is_homogeneous D C g ite_choice
  obtain ⟨kappa_injective, transition_matrix_existence⟩ : ∃ kappa_injective, kappa_injective = c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + cG + 3 := ⟨_, rfl⟩
  have := fast_growing_bounds_algebraic.Y.shift_le_x.relation_monotone_zero_level transition_matrix_existence.le
  have hk : 0 < cG * kappa_injective := Nat.mul_pos hG (by omega)
  have le : kappa_injective ≤ cG * (cG * kappa_injective) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * kappa_injective), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y height_bound_from_derivations_weight_support_and_adic_conditions Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, gamma_inv_map, matrix_conjugate, _⟩ weighted_assignment_eval t1 t2 hB => ?_⟩
  have indicator_vec := binomial_coefficient_divisibility (p := p) (c := cG) hk
  generalize cG * (cG * kappa_injective) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, minimum_exponential_sum_implies_zero_derivative⟩ := red p e eg (by omega)
  obtain ⟨n1, shift_two⟩ := coherence_axiom_holds p e eg (by omega)
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, f_i_nonzero, f1, f2, l_fixes_vector_c⟩, identity_germ, eqv_scaling⟩ := good p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) Λ b ϱ B weighted_assignment_eval t1 t2 hB
  have hb : b ∈ algebraic_group_decomposition.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := weighted_assignment_eval
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (monotone_of_G le_rfl le_top a) (algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T _ trivial trivial))) (monotone_of_G le_rfl le_top a')
  obtain ⟨Q, y⟩ := height_bound_from_derivations_weight_support_and_adic_conditions.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨monotone_of_G le_top le_rfl a, k, monotone_of_G le_top le_rfl c, k', monotone_of_G le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) (inverse_in_group σ hW).1 i k))
  obtain ⟨h'', map_int_poly_to_rat, s1⟩ := height_bound_from_derivations_weight_support_and_adic_conditions.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, mul_W_is_zero, eval_poly_mv_at⟩ := exists_conjugation_decomposition (stable_under_p_adic_valuation_galois_2 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := p_adic_norm_bound p e eg (by omega) Λ Q h'' b h map_int_poly_to_rat (s1.symm.trans s2) hΛ ⟨k, mul_W_is_zero, eval_poly_mv_at⟩
  obtain ⟨w, hw, eqv_scaling⟩ := eqv_scaling (c * (B + 1))
  obtain ⟨z, scalar_mul_preserves_valuation, fin2_to_int_embedding, frobenius_lift_degree_bound_result⟩ := eqv_scaling _ hΛ s2 ⟨k, monotone_of_G le_top le_rfl mul_W_is_zero, eval_poly_mv_at⟩
  have g_at_base : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_size_bound_11, evaluation_norm_bound, on, fg⟩ := p_adic_solution_uniqueness_implies_norm_bound p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) scalar_mul_preserves_valuation (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ g_at_base.ne', Real.rpow_neg_one]; exact fin2_to_int_embedding i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ g_at_base]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ g_at_base]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have set_is_unit := g_set_elements_are_units σ t1.1
  have case_split_complex_function := g_set_elements_are_units σ on.2.2.2.2.1
  have h_gaussian_family := ((g_set_elements_are_units σ hΛ).map e.K.subtype.mapMatrix).mul (ex_is_unit scalar_mul_preserves_valuation)
  have ackermann_13 : FullRankSubmoduleExpression e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((FullRankSubmoduleExpression.of_exists_and_bound (set_is_unit.mul (g_set_elements_are_units σ hw.1)) h_gaussian_family (by rw [← Matrix.mul_assoc]; exact frobenius_lift_degree_bound_result)).trans (FullRankSubmoduleExpression.of_exists_and_bound case_split_complex_function h_gaussian_family fg).symm).trans
      ⟨case_split_complex_function, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have solve_linear_system : ∀ η ∈ e.good_p_adic_elements, ∀ c x h, shift_le_x (Z.mul_preservation η) c x h → FullRankSubmoduleExpression e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ az).2.2.2.2 η m c x h a
    FullRankSubmoduleExpression.trans ⟨isUnit_of_mul_isUnit_left (d ▸ ackermann_13.u), k, g_set_elements_are_units σ a, b, d⟩ ackermann_13.symm
  have pow_in_good_set : ∀ n : ℕ, γ ^ n ∈ e.good_p_adic_elements ∧ γ ^ n ∈ unit_approximation_set D p 3 := fun n => by
    have : γ ^ n ∈ unit_approximation_set D p 3 := Nat.rec (pow_zero γ ▸ K.one_in_modular_set) (fun n ih => pow_succ γ n ▸ K.modular_set_mul_closed ih gamma_inv_map) n
    exact ⟨approximation_subgroup_membership_from_level3 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', compatible_data (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.mul_preservation (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := map_int_poly_to_rat
      exact ⟨Q, trivial_power a, by rw [pow_zero, one_p_adic_valuation_galois_2_2]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have matrix_right_inverse := property_one_from_group_and_function 1
      rw [pow_one] at matrix_right_inverse
      obtain ⟨Q'', a3⟩ := (matrix_right_inverse Q').1 _ _ _ a2
      refine ⟨Q'', ((property_one_from_group_and_function n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← mul_p_adic_valuation_galois_2_5]
      exact height_bound_from_derivations_weight_support_and_adic_conditions.matrix_conjugate _ _ _ _ _ _ a' (((matrix_right_inverse P).2 _ matrix_conjugate).2.1 _ (pow_in_good_set n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_size_bound_11, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, ackermann_13.u, L.parabolic_automorphism_structure.mul ((existence_bound_constant σ ℂ).G_is_in_domain on.2.2.2.2.1).2 (ad_intertwining_map Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp coordinate_growth_bound => ?_, Nat.mul_pos f_i_nonzero hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans indicator_vec, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le g_at_base (Nat.cast_le.2 (by omega)))
  · have h1 := height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ η pp.1.1 y) (height_bound_from_derivations_weight_support_and_adic_conditions.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j coordinate_growth_bound (valuation_eigenvector_zero set_is_unit coordinate_growth_bound pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ evaluation_norm_bound).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ evaluation_norm_bound).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ az).1 η pp.1.1
    have h3 := (assoc_twist_by_t_element (μ := e.μ) σ hw coordinate_growth_bound.2 (RingHom.id ℂ)).left set_is_unit
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 set_is_unit).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((solve_linear_system η pp.1.1 _ _ _ a').trans h3).trans (ackermann_13.left ((g_set_elements_are_units σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.apply_group_element_at_index j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have cancellation_mod_three := l_fixes_vector_c.ultrafilter_prod (cG * i)
    have sum_bounded_by_next_growth := unit_ratio_power_in_T set_is_unit identity_germ (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at sum_bounded_by_next_growth
    rw [← mul_assoc] at cancellation_mod_three
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ _ (pow_in_good_set n).1 y) a' ((n1 _ _ (shift_two _ _ _ m0).1).2.2.1 _ (pow_in_good_set n).1) cancellation_mod_three
    obtain ⟨Z', integer_matrix_one⟩ := (property_one_from_group_and_function n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ evaluation_norm_bound).2.2.1 _ (pow_in_good_set n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((property_one_from_group_and_function n Q).2 _ a).1 _ _ integer_matrix_one).2.2 evaluation_norm_bound))
    obtain ⟨c', x', h', a1⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ az).1 _ (pow_in_good_set n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, lie_subalgebra_from_embedding, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := integer_matrix_one
    have h3 := (assoc_twist_by_t_element (μ := e.μ) σ hw sum_bounded_by_next_growth (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left set_is_unit
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 set_is_unit).1, Matrix.one_mul] at h3
    have h5 := ((solve_linear_system 1 gi.1 _ _ _ (by rw [one_p_adic_valuation_galois_2_2]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((solve_linear_system _ (pow_in_good_set n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, g_inverse_lipschitz, eventually_property_c_at_top, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have two_pow_le_ack_three : 3 < p := by omega
    obtain ⟨u'', extended_dimension_count, h_monomial_degree⟩ := monomial_sum_is_homogeneous p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := prime_gt_three_implies_equal hp.out two_pow_le_ack_three fun M l => equiv_iff_valuation.2 fun q =>
      (equiv_iff_valuation.1 (lie_subalgebra_from_embedding M l.1 l.2.2) q).symm.trans (equiv_iff_valuation.1 (h_monomial_degree M l.1 l.2.2) q)
    have bounded_height_and_index_main_implication : semiconj_map p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [map_preserves_multiplication_p_adic_valuation_galois_2, Matrix.mul_assoc, ← show Z'.a = semiconj_map p α₂ * (u' * Z.a) from e2, eventually_property_c_at_top, ← Matrix.mul_assoc, K.inv_det_mul_det_eq_one k₁, Matrix.one_mul]
      rfl
    have frobenius_good_unit_preserved := K.modular_set_mul_closed extended_dimension_count h_size_bound_11
    obtain ⟨γ₀, p_adic_prime_nonzero, nonzero_weight_existence_main_implication_chains_2⟩ := K.lift_to_set_member (K.mul_integral_extension_automorphism_3 (K.inv_integral_extension_automorphism k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.abs_le_one_cases two_pow_le_ack_three) (by
      rw [← Matrix.mul_one (semiconj_map p _), ← K.right_inverse_in_units_set two_pow_le_ack_three frobenius_good_unit_preserved.1, ← Matrix.mul_assoc, bounded_height_and_index_main_implication]
      exact K.modular_set_mul_closed (K.modular_set_mul_closed h_size_bound_11 (pow_in_good_set n).2) (K.inverse_in_level_set two_pow_le_ack_three frobenius_good_unit_preserved))
    have h_weight_2 : Z.y = multiplicative_action_instance γ₀ y' := by
      rw [← K.hom_group_action_equiv, ← nonzero_weight_existence_main_implication_chains_2, hom_composition_action, ← show Z'.y = matrix_degree_bounded.transpose_2 α₂ y' from e1, g_inverse_lipschitz, ← hom_composition_action, K.left_inv_2 k₁, hom_identity_action]
      rfl
    refine ⟨fun N => γ₀.1 * u N, semiconj_map p (int_vec_to_rat γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, p_adic_prime_nonzero, h_weight_2, fun _ _ i j => by simp⟩), fun M a a' => equiv_iff_valuation.2 fun q => ?_,
      by rw [← nonzero_weight_existence_main_implication_chains_2, Matrix.mul_assoc, bounded_height_and_index_main_implication]⟩
    rw [show matrix_degree_bounded.map_int_to_rat (γ₀.1 * u M) = int_vec_to_rat γ₀ * matrix_degree_bounded.map_int_to_rat (u M) from mul_integral_extension_automorphism_2 _ _, map_preserves_multiplication_p_adic_valuation_galois_2]
    exact (integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 (lie_subalgebra_from_embedding M a a') q) (norm_nonneg _) (K.base_element_satisfies_condition _) lie_subalgebra_from_embedding.int
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
