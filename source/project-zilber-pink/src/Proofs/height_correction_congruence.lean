import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

variable {A : masking_structure} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem sum_elim_zero (x : ι → A.M.W) :
    multiplicative_action_instance A.M.W (matrix_map_int_to_ring A.F (right_inclusion_matrix κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [mulVec_apply_x, right_inclusion_matrix]

private theorem submodule_map_complement_bot (K : A.M.Sub ι) : K.map (matrix_map_int_to_ring A.F (right_inclusion_matrix κ ι)) = (⊥ : A.M.Sub κ).sum_submodule K :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => by
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, sum_elim_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem smul_compat_height_correction_bilinear_congruence (q : ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring A.F (q • t) = (q : A.F) • matrix_map_int_to_ring A.F t := by
  ext
  simp

private theorem fromCols_zero_one_mul_eq_one [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * right_inclusion_matrix κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, Matrix.one_apply]

private theorem submodule_inf_scaled_embedding_bot {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (q • right_inclusion_matrix κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 ?_
  have h := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hx.2)
  rw [smul_compat_height_correction_bilinear_congruence, matrix_vec_mul_smul, sum_elim_zero] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem b_scaled_formula (smul : relation_bound_matrix_map) (split : bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_3) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.delta_i (q • right_inclusion_matrix κ ι) K = finite_strict_complete_distance.theta_log_map K * Real.log |(q : ℝ)| := by
  classical
  have hlg : finite_strict_complete_distance.theta_log_map (K.map (matrix_map_int_to_ring A.F (right_inclusion_matrix κ ι))) = finite_strict_complete_distance.theta_log_map K := by
    rw [submodule_map_complement_bot, finite_strict_complete_distance.rank_direct_sum_additive, finite_strict_complete_distance.rank_bot_zero, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.local_relation_at_prime ℓ (q • right_inclusion_matrix κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * finite_strict_complete_distance.theta_log_map K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K fromCols_zero_one_mul_eq_one, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)), mul_assoc]
  rw [structure_tate_data.delta_i, funext term, ((has_sum_log_padic_val_int q).mul_right (finite_strict_complete_distance.theta_log_map K)).tsum_eq, mul_comm]

theorem main_theorem_height_correction_bilinear_congruence (smul : relation_bound_matrix_map) (split : bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_3) (zero : submodule_degree_invariance) : height_correction_scalar_diagonal := by
  intro A ι κ _ _ K q hK hq
  rw [height_correction_term_height_correction_bilinear_congruence, submodule_inf_scaled_embedding_bot hq, smul_compat_height_correction_bilinear_congruence, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (Int.cast_ne_zero.2 hq).isUnit,
    b_scaled_formula smul split hq, submodule_map_complement_bot, A.dg.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
