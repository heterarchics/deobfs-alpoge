module
public import Proofs.equidistribution_nondeg
public import Proofs.diophantine_approximation_majorant
public import Proofs.dense_convolution
public import Proofs.additive_combinatorics_sieve_20
public import Proofs.onepoint_probabilistic_bounds
public import Proofs.rational_approx_bound
public import Proofs.cone_module_approximation
public import Proofs.bounded_sum_collapse
public import Proofs.convolution_shift_compat_2
public import Proofs.frobenius_sum_decomposition
public import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace mod_p_independence_counting

def shear_matrix_shear_matrix_equidistribution (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem three_shear_matrices_properties :
    (∀ v : Fin 3, (shear_matrix_shear_matrix_equidistribution (degree_triple v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => shear_matrix_shear_matrix_equidistribution (degree_triple v) 0 0 * shear_matrix_shear_matrix_equidistribution (degree_triple v') 0 1 -
        shear_matrix_shear_matrix_equidistribution (degree_triple v) 0 1 * shear_matrix_shear_matrix_equidistribution (degree_triple v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, matrix_max_abs_entry (shear_matrix_shear_matrix_equidistribution (degree_triple v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, shear_matrix_shear_matrix_equidistribution (degree_triple v) 0 0 * ((6, 1) : ℤ × ℤ).1 + shear_matrix_shear_matrix_equidistribution (degree_triple v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [shear_matrix_shear_matrix_equidistribution, degree_triple, Matrix.det_fin_two]
  · intro v v' h_mul_self_sqrt
    fin_cases v <;> fin_cases v' <;> simp_all [shear_matrix_shear_matrix_equidistribution, degree_triple]
  · intro v
    unfold matrix_max_abs_entry
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [shear_matrix_shear_matrix_equidistribution, degree_triple]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [shear_matrix_shear_matrix_equidistribution, degree_triple]
  · unfold ht
    norm_num

theorem linear_combination_preserves_property_shear_matrix_equidistribution {R : Type} [CommRing R] [Fintype R] {A B : saturation_set → R} (h : proper_analytic_action_data (pair_height_add A B))
    (c : R) : proper_analytic_action_data fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : proper_analytic_action_data fun ω => e (pair_height_add A B ω) := h.comp (equiv_is_measurable e)
  exact proper_analytic_action_data.prod_fst_x (E' := B) (by simpa [e, pair_height_add] using h2)

open Classical in
theorem eval_agrees_on_three_points {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F)
    (hz : ∀ v, z ((((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = y v) :
    limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
        (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [canonical_submodule_pair.one_point_weighted_sum_evaluation_identity (w := fun x => z (proportional_entries_from (P : ℕ) x)) (fun i => by rw [canonical_submodule_pair.onepoint_embedding_cast_identity]; exact hz i) 6,
    ← entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation.sum_index_reindexing, canonical_submodule_pair.onepoint_embedding_cast_identity]
  congr 1
  ext x
  simp [canonical_submodule_pair.onepoint_image_finset_probabilistic_independence_bounds, canonical_submodule_pair.onepoint_embedding_cast_identity]

end mod_p_independence_counting

end additive_combinatorics_sieve
