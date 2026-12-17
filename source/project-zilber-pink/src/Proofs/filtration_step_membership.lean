module
public import Proofs.filtration_interpolation_poly

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
open entropy_decomposition_determinant Polynomial
open additive_combinatorics_sieve.basis_polynomial_construction (basis_polynomial complementary_degree_offset degree_sum_identity basis_polynomial_nat_degree_bound basis_polynomial_reflect linear_poly_coeff_zero linear_poly_coeff_succ linear_poly_pow_natDegree product_linear_poly_natDegree reflect_linear_poly_swap reflect_linear_poly_pow reflect_product_linear_poly_powers coprime_linear_forms_nonvanishing_cross_product linear_form_not_divides_constant multivariate_polynomial_identity_vanishing)

section structure_dominance_transitive_closure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem filtration_step_forward (hW : h.antitone_word_structure E s W) (n : ℤ) (w : Fin k) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h hy
  simpa using this

theorem filtration_step_backward (hW : h.antitone_word_structure E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := step_monotone_membership (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (hW.ge p.1 n) h1

theorem step_membership_with_shift (hW : h.antitone_word_structure E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    coeff_scalar_family (e + ∑ v, s v) (basis_polynomial s e (pair_eval E) p) y ∈ (sub_step E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := degree_sum_identity he p
  have moller_column_decomposition : (1 : L[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := base_case_step_membership E w hy'
    have h1 := step_degree_increment_product E w moller_column_decomposition h0 (Finset.univ.erase w) (fun u => pair_eval E u 0) (fun u => 3 * s u)
    have modular_difference_expression_derivative : ((∏ u ∈ Finset.univ.erase w, linear_poly_from_pair (pair_eval E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (product_linear_poly_natDegree _ _ _).trans_lt (by omega)
    have h2 := eval_pair_pow_j_preserves_membership E w modular_difference_expression_derivative h1 (pair_eval E w 1) (complementary_degree_offset s e w - i)
    have h_poly_expr : (linear_poly_from_pair (pair_eval E w 1) ^ (complementary_degree_offset s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, linear_poly_from_pair (pair_eval E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (complementary_degree_offset s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (linear_poly_pow_natDegree _ _)
        (product_linear_poly_natDegree _ _ _) |>.trans_lt (by omega))
    have h3 := step_degree_increment_power_specific E w h_poly_expr h2 i
    have hQ : linear_poly_from_pair (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (linear_poly_from_pair (pair_eval E w 1) ^ (complementary_degree_offset s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, linear_poly_from_pair (pair_eval E u 0) ^ (3 * s u)) * 1)) = basis_polynomial s e (pair_eval E) ⟨w, i⟩ := by
      simp only [basis_polynomial, pair_eval, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (eval_membership_respects_exponent_equality E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := filtration_step_forward E hW n w (filtration_step_backward E hW n ⟨v, i⟩ hy)
    have h0 := base_case_step_membership E w hy'
    have h1 := step_degree_increment_product E w moller_column_decomposition h0 ((Finset.univ.erase v).erase w) (fun u => pair_eval E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, linear_poly_from_pair (pair_eval E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (product_linear_poly_natDegree _ _ _).trans_lt (by omega)
    have h2 := eval_pair_pow_j_preserves_membership E w hdP h1 (pair_eval E v 1) (complementary_degree_offset s e v - i)
    have h_poly_expr : (linear_poly_from_pair (pair_eval E v 1) ^ (complementary_degree_offset s e v - i) * P).natDegree < 1 + T + (complementary_degree_offset s e v - i) :=
      natDegree_mul_le.trans_lt (by have := linear_poly_pow_natDegree (pair_eval E v 1) (complementary_degree_offset s e v - i); omega)
    have h3 := eval_pair_pow_j_preserves_membership E w h_poly_expr h2 (pair_eval E v 0) i
    have term_mrdlpp : (linear_poly_from_pair (pair_eval E v 0) ^ (i : ℕ) * (linear_poly_from_pair (pair_eval E v 1) ^ (complementary_degree_offset s e v - i) * P)).natDegree <
        1 + T + (complementary_degree_offset s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := linear_poly_pow_natDegree (pair_eval E v 0) i; omega)
    have h4 := step_degree_increment_power_specific E w term_mrdlpp h3 (3 * s w)
    have hQ : linear_poly_from_pair (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (linear_poly_from_pair (pair_eval E v 0) ^ (i : ℕ) *
        (linear_poly_from_pair (pair_eval E v 1) ^ (complementary_degree_offset s e v - i) * P)) = basis_polynomial s e (pair_eval E) ⟨v, i⟩ := by
      rw [hP, basis_polynomial, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => linear_poly_from_pair (pair_eval E u 0) ^ (3 * s u)) hwv]
      simp only [pair_eval]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (eval_membership_respects_exponent_equality E w (by simp only at hsum; omega)).1 h4

theorem filtration_index_inequality (hW : h.antitone_word_structure E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (block_matrix E s e) (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (sub_infimum E s n e)
      (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      sub_infimum E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_determinant_decomposition]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← sub_shift_identity E s n e] at h1
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (iInf_le (fun v => sub_step E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 h1)
  · exact step_membership_with_shift E hW n he p ((matrix_step_filtration_foundations.pi_mem_iff_forall _ _).1 hx.2 p) w

end structure_dominance_transitive_closure

end additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
