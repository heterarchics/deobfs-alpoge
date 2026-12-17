module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.witt_vector_unit_product
public import Proofs.binomial_triangular_matrix
public import Proofs.teichmuller_rep_linear_map
public import Proofs.zmod_coeff_map_surjective

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

theorem finite_map_property (m r : ℕ) : uniform_random_variable (fun ω (α : Fin (r + 1)) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) := by
  have h := measurable_split_coordinates (p := p) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω (α : Fin (r + 1)) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω := by
    funext ω l
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

theorem unit_det_implies {n : ℕ} {w : Matrix (Fin n) (Fin n) (witt_vector_over_Zp p)} (h : IsUnit w.det) :
    matrix_linear_independent w := by
  have e : (w.map (WittVector.constantCoeff : witt_vector_over_Zp p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : witt_vector_over_Zp p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem upper_triangular_matrix_decomposition (t : witt_vector_over_Zp p) (j : ℕ) :
    truncated_matrix_with_powers r t j = binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [truncated_matrix_with_powers, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem upper_triangular_matrix_is_invertible {t : witt_vector_over_Zp p} (ht : IsUnit t) (j : ℕ) : matrix_linear_independent (truncated_matrix_with_powers r t j) := by
  refine unit_det_implies ?_
  rw [upper_triangular_matrix_decomposition, Matrix.det_mul, elementary_matrix_det_eq_one, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem triangular_matrix_eval_invariance {ξ : encoding_function_type W (m + 1)} (hξ : full_level_property S U lam m ξ) {t : witt_vector_over_Zp p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m)) (truncated_matrix_with_powers r t (r + 1)) a = ξ (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m)) (binomial_lower_triangular_matrix r t) a := by
  have hw : truncated_matrix_with_powers r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * binomial_lower_triangular_matrix r t α l := by
    ext i l
    simp only [truncated_matrix_with_powers, Matrix.of_apply, binomial_lower_triangular_matrix, if_pos l.2, one_pow, mul_one]
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' zero_set_degree_bound_degree_bounds_and_linear_dependence]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (finite_map_property ι m r)
    (unit_det_implies (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)) fun α => ht.pow _

end spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
