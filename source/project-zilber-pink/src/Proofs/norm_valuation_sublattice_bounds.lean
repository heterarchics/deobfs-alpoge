import Proofs.local_height_descent_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace algebraic_norm_height_bounds
variable {A : masking_structure}

theorem house_log_bound_algebraic_norm_height_bounds_2 {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    log_house (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have simplified_place_product_bound : house ((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) = Q := by
    rw [show ((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1) () i : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [matrix_step_filtration_foundations.row_vector_from_pair, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [simplified_place_product_bound, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [log_house, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_q_plus_one_bound) key)

theorem map_mul_is_mul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.main_hypotheses_bundle_automorphic_transfer_framework_2) (b : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (a * b) = quotient_alg_hom_cyclotomic_quotient_ring_construction a * quotient_alg_hom_cyclotomic_quotient_ring_construction b :=
  Matrix.map_mul

theorem ring_hom_map_matrix_id {ι κ : Type} (t : Matrix κ ι ℤ) : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 t) = matrix_map_int_to_ring A.F t := by
  ext k i
  simp [matrix_map_int_to_ring, quotient_alg_hom_cyclotomic_quotient_ring_construction]

theorem pair_construction_nat_int_compatibility (e : ℕ) : matrix_step_filtration_foundations.row_vector_from_pair ((0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2), (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e = matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [matrix_step_filtration_foundations.row_vector_from_pair, matrix_map_int_to_ring]

theorem valuation_subspace_decomposition_bound (homogeneous_component_preserved_under_move : matrix_factorization_existence_main_estimates_and_descent) (frame_condition : frame_metric_structure A) {q : Nat.Primes} {n : A.X q}
    (h_patch : A.B.scalar_operator_bounded q n) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q j : ℕ} (hc : IsCoprime s (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relation_defect q (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)) S ≠ ∞) :
    A.B.prime_eval_at_point q S n ≤ A.B.prime_eval_at_point q (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.prime_eval_at_point q (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relation_defect q (matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homogeneous_component_preserved_under_move A.main_hypotheses_bundle_automorphic_transfer_framework_2 s Q hc
  obtain ⟨hinv, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (m (j + 1)))
  have ht' : t = matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 e₀ * m (j + 1) := by rw [homogeneous_form_eval_diophantine_approximation_main_2, pair_construction_nat_int_compatibility]
  have subfield_membership_2 : quotient_alg_hom_cyclotomic_quotient_ring_construction t = matrix_map_int_to_ring A.F e₀ * quotient_alg_hom_cyclotomic_quotient_ring_construction (m (j + 1)) := by rw [ht', map_mul_is_mul, ring_hom_map_matrix_id]
  have himage : (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : A.M.Sub Unit) = S₁.map (matrix_map_int_to_ring A.F e₀) := by
    rw [subfield_membership_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  have submodule_map_eq : (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction t) (⊥ : A.M.Sub Unit)).map (quotient_alg_hom_cyclotomic_quotient_ring_construction (m (j + 1))) =
      S₁ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [subfield_membership_2, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]
  have hS := frame_condition.1.det_is_unit_5 q (m (j + 1)) (m' (j + 1)) S n hinv h_patch
  have hK := frame_condition.1.det_is_unit_5 q (m (j + 1)) (m' (j + 1)) (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (quotient_alg_hom_cyclotomic_quotient_ring_construction t) (⊥ : A.M.Sub Unit)) n
    hinv h_patch
  rw [submodule_map_eq] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.conjugate_tau q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.uniform_avg_eq, (A.filter_add_step q).lattice_map_bot_is_bot]
  have h_avg_point_eq : A.B.conjugate_tau q (S₁ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.conjugate_tau q S₁ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 e₀ ⊥ := by
    rw [A.B.image_intersection, hbot]
  have hle : (A.B.conjugate_tau q S₁).map e₀ ≤ A.B.conjugate_tau q (S₁.map (matrix_map_int_to_ring A.F e₀)) := by
    have h := A.B.tate_data q (matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 e₀) S₁
    rwa [A.B.op_matrix_map_eq, ring_hom_map_matrix_id] at h
  have base_result_concludes_main_package : A.B.op q t (A.B.conjugate_tau q S) ≤ (A.B.conjugate_tau q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.op_matrix_map_eq]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (A.B.tate_data q _ S)
  have hrel : (A.filter_add_step q).T.rel (A.B.conjugate_tau q (S₁.map (matrix_map_int_to_ring A.F e₀))) ((A.B.conjugate_tau q S₁).map e₀) ≤
      A.B.relation_defect q t S := by
    rw [structure_tate_data.relation_defect, himage]
    exact ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ base_result_concludes_main_package
  have log_bound_2 := ring_like_structure_on_relation.height_bound_under_map_shift_lift_convexity e₀ (A.B.approx_dual_basis q S₁).1 (h_avg_point_eq ▸ (A.B.approx_dual_basis q _).1)
    (A.B.approx_dual_basis q (S₁.map (matrix_map_int_to_ring A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [structure_tate_data.prime_eval_at_point]
  rw [h_avg_point_eq]
  linarith [ENNReal.toReal_mono hfin hrel]

end algebraic_norm_height_bounds

open algebraic_norm_height_bounds in
theorem sublattice_intersection_inequality_namespace_entry : algebraic_norm_height_bounds := by
  intro homogeneous_component_preserved_under_move A q n s Q j S 𝔓 frame_condition h_patch hQ hc hs h_intro_77 hq t
  obtain ⟨kernel_nonzero, hvol⟩ := frame_condition.2 t S (j * Real.log Q) (insert q 𝔓) h_intro_77
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => house_log_bound_algebraic_norm_height_bounds_2 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := valuation_subspace_decomposition_bound homogeneous_component_preserved_under_move frame_condition h_patch hc S (kernel_nonzero q)
  have hlg : finite_strict_complete_distance.theta_log_map (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : A.M.Sub Unit) ≤ 1 := by
    have h := finite_strict_complete_distance.val_strictMono_x.monotone (le_top : (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : A.M.Sub Unit) ≤ ⊤)
    rwa [finite_strict_complete_distance.rank_top_formula, Fintype.card_unit, Nat.cast_one, one_mul, A.lift_sum_formula] at h
  have h_sq_bound_2 : 0 ≤ log_discr_bound A.F := by unfold log_discr_bound; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_sq_bound_2 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [local_height_with_log_weight, bound_expression_main_estimates_and_descent]
  push_cast at hvol ⊢
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
