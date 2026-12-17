import Proofs.bilinear_form_height_correction

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms Matrix

namespace degree_subtract_image_bound

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_row_scaling_identity (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    left_inclusion_matrix κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, left_inclusion_matrix]

theorem from_cols_zero_one_mul_from_rows_smul_one (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) = c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem from_rows_natAbs_bound [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ} (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem submodule_inf_bound (A : masking_structure) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ) ≤
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matrix_map_int_to_ring A.F (c • right_inclusion_matrix κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : multiplicative_action_instance A.M.W (matrix_map_int_to_ring A.F t) x = 0 := (Submodule.mem_bot A.F).1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hx.2)
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [matrix_vec_mul_sub, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [mulVec_apply_x, Pi.zero_apply, matrix_map_int_to_ring, Matrix.map_apply] at this
    simpa [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix] using this
  · simp only [mulVec_apply_x, matrix_map_int_to_ring, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [right_inclusion_matrix, one_apply]

end degree_subtract_image_bound

open degree_subtract_image_bound in
theorem assembly_degree_bound_main_assembly (mul : valuation_dimension_and_covering_bounds.matrix_product_submodule_identities) (g_S_bound : valuation_dimension_and_covering_bounds.integer_matrix_invertibility) (proj : valuation_dimension_and_covering_bounds.block_diagonal_decomposition)
    (smul : valuation_dimension_and_covering_bounds.height_correction_scalar_diagonal) (congr : valuation_dimension_and_covering_bounds.height_correction_congruence_invariance) : degree_subtract_image_bound := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change valuation_dimension_and_covering_bounds.height_correction_term_height_correction_bilinear_congruence A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have existence_of_differentiable_determinant_function : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) :=
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf hS (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot κ))
  have hmul := mul A (left_inclusion_matrix κ ι) g S hS
  rw [matrix_row_scaling_identity, congr A g ((q : ℤ) • right_inclusion_matrix κ ι) _ (submodule_inf_bound A t _ S), smul A _ _ existence_of_differentiable_determinant_function hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have h_zero_locus_prop := g_S_bound A g (fromCols 0 1) (q : ℤ) q S hS hq' (from_cols_zero_one_mul_from_rows_smul_one t _) (from_rows_natAbs_bound ht)
  have h_k_g_snd := proj A (S.map (matrix_map_int_to_ring A.F g)) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hS)
  have hrows := integer_matrix_height_bounds.sparse_matrix_log_bound (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := integer_matrix_height_bounds.log_linear_upper_bound_by_entropy (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := integer_matrix_height_bounds.log_two_linear_bound (Fintype.card (κ ⊕ ι))
  rw [finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring A.F t) S, add_mul] at h_zero_locus_prop
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
