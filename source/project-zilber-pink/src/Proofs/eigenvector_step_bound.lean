module
public import Proofs.submodule_step_truncation
public import Proofs.height_map_lower_bound
public import Proofs.indicator_matrix_lattice
public import Proofs.pow_submodule_relation
public import Proofs.pi_map_submodule_rank
public import Proofs.linear_factor_splits

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_coloring_bounds
open submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem matrix_pow_mul_inverse_eq_one (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    matrix_step_filtration_foundations.left_J_negation g e * matrix_step_filtration_foundations.left_J_negation g⁻¹ e = 1 := by
  rw [← matrix_step_filtration_foundations.mul_anti, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), matrix_step_filtration_foundations.matrix_fn_identity]

theorem eigenvector_matrix_nonsingular (E : h.matrix_family_structure k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem step_submodule_bound (E : h.matrix_family_structure k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin e) U ≤ sub_step E v a e := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_right_inverse (matrix_pow_mul_inverse_eq_one (E.g v) (eigenvector_matrix_nonsingular E v) e) U]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ?_
  rw [← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow]
  exact matrix_step_filtration_foundations.pi_map_mono hU

theorem combined_step_bound (E : h.matrix_family_structure k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.antitone_word_structure E s W) (n : ℤ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (sub_infimum E s n (2 * ∑ v, s v + 1)).sum_submodule
        (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_monotone (le_iInf fun v => step_submodule_bound E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow]
    refine matrix_step_filtration_foundations.pi_map_mono fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end submodule_step_coloring_bounds
end additive_combinatorics_sieve.Field
