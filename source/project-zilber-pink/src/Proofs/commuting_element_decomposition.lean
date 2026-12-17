import Proofs.commuting_element_lifts
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
import Proofs.trace_zero_adjoin
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4
open Matrix Finset NormedSpace Filter Topology
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by section_data theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound map_int_to_rat admissible_automorphism quaternion_structure contraction_condition_matrix_determinant_diophantine_approximation)
open matrix_determinant_diophantine_approximation.A
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z A B : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {g h : sq_matrix D.n ℝ} {x y : vec_2 D.n ℝ}
open matrix_determinant_diophantine_approximation (spectral_and_orbit_bound h_evaluation_property polynomial_bound_property_matrix_determinant_diophantine_approximation_2 hypothesis_c_matrix_determinant_diophantine_approximation)
open descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
variable {X : ℕ} {q : ℚ}
theorem commuting_element_decomposition (fromBlocks_anti_commutator_with_J : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (decomposition_implies_height_bound : hypothesis_c_matrix_determinant_diophantine_approximation) (n m : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 33) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (D : data_bundle_almost_complex_lattice_automorphic) ρ ψ a z y t e X q, D.n ≤ n → lie_algebra_data (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ over_morphism_component_properties ψ * rotated_exponential ρ z x = Pᵀ * P ∧ (∀ b ∈ TransferData ρ a d, b ∈ delta_to_real_matrix.range) ∧ boolean_formula (N := N) {b | Commute b (over_morphism_component_properties a)}
      (Submodule.span ℤ (TransferData ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, abs_le_one_cases, h3⟩ := And.intro (decomposition_implies_height_bound n) (And.intro (fromBlocks_anti_commutator_with_J n) (trace_zero_adjoin_existence m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * abs_le_one_cases, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, embed_to_r_vector⟩ := R.pair
  have o : D.matroid_isomorphism D 1 := (p.inv 0).2.1 ▸ unit_mul_closed (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, coefficient_true_branch, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (bounded_scalar_multiple_iff.2 ⟨1, one_pos, le_rfl, 1, by simp [rational_to_real_embedding_preserves]⟩)
    ⟨R.cut.2.1, by simp [rational_to_real_embedding_preserves]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x coefficient_true_branch
  obtain ⟨P, P', i, modular_e4⟩ := posdef_cholesky_decomposition_commuting_element_lifts (show (over_morphism_component_properties ψ * rotated_exponential ρ z x).PosDef from relation_transfer_on_X p R.cut.2.1 embed_to_r_vector hx)
  have i' := mul_eq_one_comm.1 i
  choose k kappa_injective matrix_right_inverse matrix_left_inverse using fun j => bounded_scalar_multiple_iff.1 (R.den.1 j)
  have span_of_pair : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • over_morphism_component_properties (ρ j) ∈ delta_to_real_matrix.range := ⟨∏ j, k j, prod_pos fun j _ => kappa_injective j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (matrix_right_inverse j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (matrix_left_inverse j) _⟩
  have int : ∀ b ∈ TransferData ρ a d, b ∈ delta_to_real_matrix.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := bounded_scalar_multiple_iff.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [linear_map_from_basis, smul_sum, smul_comm d, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, over_morphism_component_properties a} ∪ Set.range fun j => d • linear_map_from_basis ρ (int_to_rat_coe (cast_vec_int_to_rat (U.1ᵀ j)))
  have s1 : s ⊆ TransferData ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (over_morphism_component_properties a)ᵀ * (Pᵀ * P) = Pᵀ * P * -over_morphism_component_properties a := by
    rw [← modular_e4, ← mul_assoc, anti_schur_for_a p, neg_mul, mul_neg, mul_assoc, mul_assoc, (commute_with_rotated_exponential p (.refl _) (commute_representation_with_a p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (sq_matrix m ℝ)) = {b | Commute b (over_morphism_component_properties a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (commute_representation_with_a p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← rational_to_real_embedding_preserves, ← representation_map_on_basis_vector, ← one_mulVec (Pi.single j 1), ← map_one delta_to_real_matrix, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, rho_linear_map_apply, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (continuous_linear_map_pi_proj ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • linear_map_from_basis ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (centralizer_in_adjoin p embed_to_r_vector R.eventually_bounded_equiv u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (matrix_conjugate i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (span_of_pair.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine trace_bound_frobenius i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [over_morphism_component_properties, trace, mul_apply] using this) two_pos.le
      refine trace_bound_frobenius (y := -(d • linear_map_from_basis ρ (L.left_mult_conjugation D.L x *ᵥ int_to_rat_coe (cast_vec_int_to_rat (U.1ᵀ j))))) i (by
        simp only [← modular_e4, transpose_smul, smul_mul_assoc, ← mul_assoc, anti_schur_for_representation p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, rho_commutes_with_rotated_exponential p hx, mul_assoc]) (by positivity) ?_
      have bound_iterated := (trace_scaling_relation R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (nonneg_centralizer_extension hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound_iterated d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact computable_pred_nat_le_computable_function_closure_5 span_of_pair (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans span_of_pair)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans span_of_pair)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (over_morphism_component_properties a)ᵀ * bᵀ = bᵀ * (over_morphism_component_properties a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have h_gaussian_step : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (sigma_is_unit i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * over_morphism_component_properties a = over_morphism_component_properties a * y from h_gaussian_step.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * over_morphism_component_properties a - aQ * y - (over_morphism_component_properties a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, modular_e4, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4
