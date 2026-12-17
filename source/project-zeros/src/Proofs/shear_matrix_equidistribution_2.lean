module
public import Proofs.equidistribution_scalar_mult
public import Proofs.digit_approximation
public import Proofs.dense_convolution_decomposition
public import Proofs.exceptional_set_existence
public import Proofs.onepoint_weighted_sum_bounds
public import Proofs.rational_approximation_bound
public import Proofs.cone_module_bounds
public import Proofs.bounded_sieve_integrability
public import Proofs.convolution_shift_compat
public import Proofs.frobenius_twist_sum_properties
public import Proofs.independence_factorization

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

theorem linear_combination_preserves_property_shear_matrix_equidistribution {R : Type} [CommRing R] [Fintype R] {A B : product_finite_type → R} (h : uniform_random_variable (shifted_pair A B))
    (c : R) : uniform_random_variable fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : uniform_random_variable fun ω => e (shifted_pair A B ω) := h.comp (equiv_is_valid e)
  exact uniform_random_variable.fst_2 (E' := B) (by simpa [e, shifted_pair] using h2)

open Classical in
theorem eval_agrees_on_three_points {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F)
    (hz : ∀ v, z ((((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = y v) :
    limit_of_frobenius_twists (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
        (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [canonical_submodule_pair.eval_eq_image_sum_mod_p (w := fun x => z (onepoint_embedding_zmodp_to_k (P : ℕ) x)) (fun i => by rw [canonical_submodule_pair.onepoint_embedding_cast_identity]; exact hz i) 6,
    ← entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation.sum_index_reindexing, canonical_submodule_pair.onepoint_embedding_cast_identity]
  congr 1
  ext x
  simp [canonical_submodule_pair.threshold_Y_S, canonical_submodule_pair.onepoint_embedding_cast_identity]

end mod_p_independence_counting

end additive_combinatorics_sieve
