module

public import Proofs.lattice_valuation_filtration
public import Proofs.truncation_matrix_poly_mul

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M)

theorem cocycle_determines_invariants {N : finite_strict_complete_distance.{0} K} {𝔞 : integral_element_structure N} {𝔟 : integral_element_structure M} (h : ∀ e, neg_log (𝔞.b e) = neg_log (𝔟.b e)) :
    𝔞.rank_in_subset = 𝔟.rank_in_subset ∧ (𝔞.bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ 𝔞.sup_value = 𝔟.sup_value := by
  simp only [integral_element_structure.bdd_above_condition, integral_element_structure.sup_value, integral_element_structure.rank_in_subset, h, and_self]

theorem cocycle_increment_tendsto_rotation_number (q : ℕ) : Tendsto (fun e => neg_log (𝔟.b (e + q)) - neg_log (𝔟.b e)) atTop (𝓝 (q * 𝔟.rank_in_subset)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.valuation_diff_tendsto_global.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.rank_in_subset]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def sup_submodule (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem truncation_map_monotone (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [trunc_eq_trunc_matrix_one q e, ← trunc_mul_trunc_matrix_poly (e' := e + 1) (by simp), ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
    exact sub_map_mono _ (poly_trunc_bound 𝔟.sat.mul fun j hj => by simp; omega)

theorem polynomial_map_bounded_by_sup (p : K[X]) (e q : ℕ) : (𝔟.b e).map (poly_shift_matrix p e q) ≤ sup_submodule 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← trunc_mul_trunc_matrix_poly le_rfl q, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
  exact sub_map_mono _ (poly_trunc_bound 𝔟.sat.mul fun j hj => by omega)

theorem sup_submodule_degree_equals_rotation (q : ℕ) : neg_log (sup_submodule 𝔟 q) = q * 𝔟.rank_in_subset := by
  have h := (valued_complete_lattice.val_monotone_tendsto_iSup (L := M.Sub (Fin q)) (truncation_map_monotone 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (cocycle_increment_tendsto_rotation_number 𝔟 q)
  rw [rank_decomposition_via_kernel_image (X_pow_bot_is_bot q e) (X_pow_bot_eq_top_map q e) (𝔟.b (e + q)),
    (IsCompatibleWith.predicate_contains_x_pow 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem sup_submodule_truncation_compatibility {q q' : ℕ} (h : q ≤ q') : (sup_submodule 𝔟 q').map (trunc K q q') = sup_submodule 𝔟 q := by
  simp only [sup_submodule, map_iSup_commutes, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, trunc_transitive h]

theorem polynomial_shift_bound (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (sup_submodule 𝔟 q).map (poly_shift_matrix (r * X ^ i) q n) ≤ sup_submodule 𝔟 n := by
  simp only [sup_submodule, map_iSup_commutes, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, trunc_mul_X_pow_compat r hn]
  exact iSup_le fun e => polynomial_map_bounded_by_sup 𝔟 _ e n

theorem polynomial_self_map_bound (r : K[X]) (q : ℕ) : (sup_submodule 𝔟 q).map (poly_shift_matrix r q q) ≤ sup_submodule 𝔟 q := by
  simpa using polynomial_shift_bound 𝔟 r (i := 0) (le_refl q)

theorem sup_submodule_shift_identity (q i : ℕ) : (sup_submodule 𝔟 (q + i)).reindex_T (poly_shift_matrix (X ^ i) q (q + i)) = sup_submodule 𝔟 q := by
  refine (submodule_antisymm_via_rank (sub_map_le_iff_le_comap.1 ?_) ?_).symm
  · simpa using polynomial_shift_bound 𝔟 1 (le_refl (q + i))
  · have h := rank_decomposition_via_kernel_image (X_pow_bot_is_bot i q) (X_pow_bot_eq_top_map i q) (sup_submodule 𝔟 (q + i))
    rw [sup_submodule_truncation_compatibility 𝔟 (Nat.le_add_left i q), sup_submodule_degree_equals_rotation, sup_submodule_degree_equals_rotation, Nat.cast_add] at h
    rw [sup_submodule_degree_equals_rotation]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem inverse_cocycle_identity (e : ℕ) : (matrix_to_companion_matrix g e)⁻¹ = matrix_to_companion_matrix g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← charpoly_mul_reversal, Matrix.mul_nonsing_inv g hg.isUnit, charpoly_one_x])

theorem preimage_under_inverse_cocycle {e : ℕ} (A : M.Sub (Fin e)) : A.reindex_T (matrix_to_companion_matrix g e) = A.map (matrix_to_companion_matrix g⁻¹ e) := by
  rw [comap_eq_map_inv_of_invertible (charpoly_det_nonzero hg e), inverse_cocycle_identity hg]

theorem cocycle_submodule_is_cauchy : good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => (𝔟.b e).reindex_T (matrix_to_companion_matrix g e) := by
  simp only [preimage_under_inverse_cocycle hg]
  simpa using 𝔟.sat.F_gl_action_compat (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def local_deriv_bound : integral_element_structure M := ⟨_, cocycle_submodule_is_cauchy 𝔟 hg⟩

theorem basis_map_eq_lifted (q : ℕ) : 𝔟.truncation_submodule g q = sup_submodule (local_deriv_bound 𝔟 hg) q := rfl

theorem lifted_element_preserves : (local_deriv_bound 𝔟 hg).rank_in_subset = 𝔟.rank_in_subset :=
  (cocycle_determines_invariants fun e => (rank_map_eq_rank_of_ker_trivial (ker_injective_matrix_is_bot (charpoly_det_nonzero hg e)) _).symm.trans
    (congrArg neg_log (map_comap_id_of_invertible (charpoly_det_nonzero hg e) _))).1

theorem basis_map_formula (q : ℕ) : neg_log (𝔟.truncation_submodule g q) = q * 𝔟.rank_in_subset := by rw [basis_map_eq_lifted 𝔟 hg, sup_submodule_degree_equals_rotation, lifted_element_preserves]

theorem submodule_map_commute (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (truncated_inverse_product g q e) = (A.reindex_T (matrix_to_companion_matrix g e)).map (trunc K q e) := by
  rw [comap_eq_map_inv_of_invertible (charpoly_det_nonzero hg e), matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, truncated_inverse_product]

omit hg in
theorem product_cocycle_rotation_degree_bounds (e : ℕ) : pair_to_monomial_matrix (matrix_to_pair g) e * matrix_to_companion_matrix g e = g.det ^ (e - 1) • (mv_polynomial_var_image K 1 0 * trunc K 1 e) := by
  rw [matrix_map_vec_mul]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [pair_to_monomial_matrix, matrix_to_pair, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, mv_polynomial_var_image, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem basis_map_one_eq : (𝔟.truncation_submodule g 1).map (mv_polynomial_var_image K 1 0) = 𝔟.ef (matrix_to_pair g) := by
  rw [integral_element_structure.truncation_submodule, map_iSup_commutes]
  refine iSup_congr fun e => ?_
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, ← submodule_map_smul_matrix_eq (hg.isUnit.pow (e - 1)), ← product_cocycle_rotation_degree_bounds, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings,
    map_comap_id_of_invertible (charpoly_det_nonzero hg e)]

omit hg in
theorem constant_submodule_map_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (singletons_iInf fun _ => S).map t ≤ singletons_iInf fun _ => S := by
  have h : ∀ n, (singletons_iInf fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    ext_of_mem fun x => (pi_sub_mem_iff _ x).trans mem_sub_pow.symm
  rw [h, h]
  exact sub_pow_map_le t S

theorem const_theta_identity (S : M.Sub Unit) (q : ℕ) : (integral_element_structure.const S).truncation_submodule g q = singletons_iInf fun _ => S := by
  refine submodule_antisymm_via_rank (iSup_le fun e => ?_) ?_
  · rw [← submodule_map_commute hg]
    exact constant_submodule_map_le _ S
  · simp [rank_iSup_family, basis_map_formula _ hg, integral_element_structure.const_growth_rate]

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
