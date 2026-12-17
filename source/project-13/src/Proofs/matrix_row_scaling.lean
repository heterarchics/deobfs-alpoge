import Proofs.lattice_height_properties
import Proofs.degree_bound_assembly
import Proofs.degree_bound_filtration

section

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

theorem fromCols_fromRows_mul_smul_one (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem fromRows_natAbs_bound [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem submodule_inf_bound_fromRows (A : masking_structure) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ) ≤
      matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matrix_map_int_to_ring A.F (c • right_inclusion_matrix κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : base_tag_true A.M.W (matrix_map_int_to_ring A.F t) x = 0 := (Submodule.mem_bot A.F).1 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 hx.2)
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [matrix_toLin_sub_apply, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [mulVec_apply_x, Pi.zero_apply, matrix_map_int_to_ring, Matrix.map_apply] at this
    simpa [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix] using this
  · simp only [mulVec_apply_x, matrix_map_int_to_ring, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [right_inclusion_matrix, one_apply]

end degree_subtract_image_bound

open degree_subtract_image_bound in
theorem alias_of_matrix_identities (mul : valuation_dimension_and_covering_bounds.height_additivity_general) (mapped_sub : valuation_dimension_and_covering_bounds.integer_matrix_invertibility) (proj : valuation_dimension_and_covering_bounds.block_diagonal_decomposition)
    (smul : valuation_dimension_and_covering_bounds.height_diagonal_scaling) (congr : valuation_dimension_and_covering_bounds.height_correction_congruence_invariance) : degree_subtract_image_bound := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change valuation_dimension_and_covering_bounds.defect_of_submodule A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have existence_of_differentiable_determinant_function : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf hS (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot κ))
  have hmul := mul A (left_inclusion_matrix κ ι) g S hS
  rw [matrix_row_scaling_identity, congr A g ((q : ℤ) • right_inclusion_matrix κ ι) _ (submodule_inf_bound_fromRows A t _ S),
      smul A _ _ existence_of_differentiable_determinant_function hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have h_zero_locus_prop := mapped_sub A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromCols_fromRows_mul_smul_one t _)
      (fromRows_natAbs_bound ht)
  have h_k_g_snd := proj A (S.map (matrix_map_int_to_ring A.F g)) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS)
  have hrows := integer_matrix_height_bounds.fromRows_log_bound (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := integer_matrix_height_bounds.mul_log_le_factorial_log (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := integer_matrix_height_bounds.mul_log2_le_factorial_log (Fintype.card (κ ⊕ ι))
  rw [finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring A.F t) S, add_mul] at h_zero_locus_prop
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open bounded_height_framework.algebraic_number_theory_minkowski

namespace log_two_hr_nonneg_lemma

theorem log_two_hr_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end log_two_hr_nonneg_lemma

theorem opaque_implication_with_degree_bounds (indicator_nnreal_module_map_teichmuller : degree_bound_main_assembly.degree_lower_bound_with_prime_correction) : log_two_hr_nonneg_lemma := by
  intro A k E e he hR
  have h := indicator_nnreal_module_map_teichmuller A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := log_two_hr_nonneg_lemma.log_two_hr_nonneg E.H E.total_rank_sum hR
  have hsq : 0 ≤ (E.total_rank_sum : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end
