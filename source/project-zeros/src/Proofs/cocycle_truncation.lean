module
public import Proofs.rank_filtration_monotone
public import Proofs.trunc_coeff_matrix

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M)

theorem cocycle_determines_invariants {N : finite_strict_complete_distance.{0} K} {𝔞 : integral_element_structure N} {𝔟 : integral_element_structure M} (h : ∀ e, is_pow_of_succ (𝔞.b e) = is_pow_of_succ (𝔟.b e)) :
    𝔞.rank_in_subset = 𝔟.rank_in_subset ∧ (𝔞.bdd_above_condition ↔ 𝔟.bdd_above_condition) ∧ 𝔞.sup_value = 𝔟.sup_value := by
  simp only [integral_element_structure.bdd_above_condition, integral_element_structure.sup_value, integral_element_structure.rank_in_subset, h, and_self]

theorem telescoping_b_limit (q : ℕ) : Tendsto (fun e => is_pow_of_succ (𝔟.b (e + q)) - is_pow_of_succ (𝔟.b e)) atTop (𝓝 (q * 𝔟.rank_in_subset)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.tendsto_b_step_to_step_size.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => is_pow_of_succ (𝔟.b (e + i))) q

def sup_truncation_submodule (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem truncation_monotone_cocycle_rotation_degree_bounds (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := by
  intro e e' h
  have hp : (1 : K[X]).natDegree + e ≤ e' := by simpa using h
  calc (𝔟.b e).map (trunc K q e) = ((𝔟.b e).map (poly_coeff_matrix_matrix_step_filtration_foundations 1 e e')).map (trunc K q e') := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, trunc_mul_trunc_poly hp, trunc_eq_trunc_one]
    _ ≤ _ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (polynomial_map_bound (base_condition_implies_main 𝔟.sat) fun j hj => by simp; omega)
theorem truncation_bounded_by_sup (p : K[X]) (e q : ℕ) : (𝔟.b e).map (poly_coeff_matrix_matrix_step_filtration_foundations p e q) ≤ sup_truncation_submodule 𝔟 q := by
  rw [← trunc_mul_trunc_poly (le_refl (p.natDegree + e)) q, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (polynomial_map_bound (base_condition_implies_main 𝔟.sat) fun j hj => by omega)).trans
    (le_iSup (fun e => (𝔟.b e).map (trunc K q e)) _)

theorem sup_truncation_measure (q : ℕ) : is_pow_of_succ (sup_truncation_submodule 𝔟 q) = q * 𝔟.rank_in_subset := by
  have h := (valued_complete_lattice.monotone_val_tendsto_iSup (truncation_monotone_cocycle_rotation_degree_bounds 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique h ((telescoping_b_limit 𝔟 q).congr fun e => ?_)
  rw [rank_decomposition_via_kernel_image (shift_trunc_annihilator_trivial q e) (trunc_annihilator_of_trunc q e) (𝔟.b (e + q)),
    (IsCompatibleWith.monomial_degree_bound_cocycle_rotation_degree_bounds 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem trunc_map_compatibility {q q' : ℕ} (h : q ≤ q') : (sup_truncation_submodule 𝔟 q').map (trunc K q q') = sup_truncation_submodule 𝔟 q := by
  simp only [sup_truncation_submodule, finite_strict_complete_distance.map_sup_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, trunc_mul_trunc_composition h]
theorem map_trunc_bound (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (sup_truncation_submodule 𝔟 q).map (poly_coeff_matrix_matrix_step_filtration_foundations (r * X ^ i) q n) ≤ sup_truncation_submodule 𝔟 n := by
  simp only [sup_truncation_submodule, finite_strict_complete_distance.map_sup_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, trunc_mul_shifted_poly r hn]
  exact iSup_le fun e => truncation_bounded_by_sup 𝔟 _ e n
theorem map_trunc_self_bound (r : K[X]) (q : ℕ) : (sup_truncation_submodule 𝔟 q).map (poly_coeff_matrix_matrix_step_filtration_foundations r q q) ≤ sup_truncation_submodule 𝔟 q := by
  simpa using map_trunc_bound 𝔟 r (i := 0) (q := q) (n := q) (by omega)

theorem trunc_preimage_X_pow (q i : ℕ) : (sup_truncation_submodule 𝔟 (q + i)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) q (q + i)) = sup_truncation_submodule 𝔟 q := by
  have hle : sup_truncation_submodule 𝔟 q ≤ (sup_truncation_submodule 𝔟 (q + i)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) q (q + i)) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (by simpa using map_trunc_bound 𝔟 1 (i := i) (q := q) le_rfl)
  refine (eq_of_le_and_rank_le_cocycle_rotation_degree_bounds hle ?_).symm
  have h := rank_decomposition_via_kernel_image (shift_trunc_annihilator_trivial i q) (trunc_annihilator_of_trunc i q) (sup_truncation_submodule 𝔟 (q + i))
  rw [trunc_map_compatibility 𝔟 (Nat.le_add_left i q)] at h
  push_cast [sup_truncation_measure] at h ⊢
  linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem inverse_transition_eq_transition_inv (e : ℕ) : (matrix_from_poly_coeffs g e)⁻¹ = matrix_from_poly_coeffs g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← mul_anti, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_fn_identity]
theorem preimage_map_transition_inv {e : ℕ} (A : M.Sub (Fin e)) : A.preimage_2 (matrix_from_poly_coeffs g e) = A.map (matrix_from_poly_coeffs g⁻¹ e) := by
  rw [inverse_map_of_invertible (matrix_map_det_nonzero hg e), inverse_transition_eq_transition_inv hg]
theorem basis_stable_under_transition : approximation_data_field_sieve_construction.truncation_cone_approximation fun e => (𝔟.b e).preimage_2 (matrix_from_poly_coeffs g e) := by
  simp only [preimage_map_transition_inv hg]
  exact 𝔟.sat.gamma_order_equiv (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

def p_adic_lift_bound : integral_element_structure M := ⟨_, basis_stable_under_transition 𝔟 hg⟩
theorem equiv_basis_action_eq (q : ℕ) : 𝔟.truncation_submodule g q = sup_truncation_submodule (p_adic_lift_bound 𝔟 hg) q := rfl
private theorem equiv_basis_degree_preserved (e : ℕ) : is_pow_of_succ ((p_adic_lift_bound 𝔟 hg).b e) = is_pow_of_succ (𝔟.b e) := by
  rw [show (p_adic_lift_bound 𝔟 hg).b e = _ from preimage_map_transition_inv hg (𝔟.b e)]
  exact rank_map_of_ker_trivial (ker_invertible_matrix_trivial (matrix_map_det_nonzero (by simpa using hg) e)) _
theorem equiv_basis_shift_preserved : (p_adic_lift_bound 𝔟 hg).rank_in_subset = 𝔟.rank_in_subset := (cocycle_determines_invariants (equiv_basis_degree_preserved 𝔟 hg)).1
theorem degree_of_group_action (q : ℕ) : is_pow_of_succ (𝔟.truncation_submodule g q) = q * 𝔟.rank_in_subset := by
  rw [equiv_basis_action_eq 𝔟 hg, sup_truncation_measure, equiv_basis_shift_preserved]
theorem map_composition_trunc (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (trunc_times_inverse g q e) = (A.preimage_2 (matrix_from_poly_coeffs g e)).map (trunc K q e) := by
  rw [preimage_map_transition_inv hg, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← inverse_transition_eq_transition_inv hg]
  rfl
omit hg in
private theorem scalar_adjugate_det_formula (c : K) (e : ℕ) :
    row_vector_from_pair (c • matrix_to_pair g) e * matrix_from_poly_coeffs g e = (c * g.det) ^ (e - 1) • (crt_push_filter K 1 0 * trunc K 1 e) := by
  rw [matrix_map_vec_mul]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [row_vector_from_pair, crt_push_filter, trunc, Matrix.mul_apply, matrix_to_pair, Matrix.det_fin_two]
  · ring
  · left
    ring
omit hg in
theorem adjugate_det_formula (e : ℕ) : row_vector_from_pair (matrix_to_pair g) e * matrix_from_poly_coeffs g e = g.det ^ (e - 1) • (crt_push_filter K 1 0 * trunc K 1 e) := by
  simpa using scalar_adjugate_det_formula (g := g) 1 e
theorem map_one_action_eq : (𝔟.truncation_submodule g 1).map (crt_push_filter K 1 0) = 𝔟.support_pair (matrix_to_pair g) := by
  rw [← 𝔟.smul_eq_filtration_winding_number_lattice _ (inv_ne_zero hg)]
  simp only [integral_element_structure.truncation_submodule, integral_element_structure.support_pair, finite_strict_complete_distance.map_sup_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, preimage_map_transition_inv hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := scalar_adjugate_det_formula (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← inverse_transition_eq_transition_inv hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e))]
omit hg in
theorem sup_map_matrix_inequality {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (singletons_iInf fun _ => S).map t ≤ singletons_iInf fun _ => S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  refine (pi_mem_iff_forall _ _).2 fun j => ?_
  convert Submodule.sum_mem (t := .univ) _ fun i _ =>
    Submodule.smul_mem _ (t j i) ((pi_mem_iff_forall _ _).1 hx i) using 1
  ext
  simp [mulVec_apply_x]
theorem const_theta_identity (S : M.Sub Unit) (q : ℕ) : (integral_element_structure.const S).truncation_submodule g q = singletons_iInf fun _ => S := by
  have hle : (integral_element_structure.const S).truncation_submodule g q ≤ singletons_iInf fun _ => S := iSup_le fun e =>
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (by rw [preimage_map_transition_inv hg]; exact sup_map_matrix_inequality _ _)).trans (sup_map_matrix_inequality _ _)
  refine eq_of_le_and_rank_le_cocycle_rotation_degree_bounds hle ?_
  simp [degree_of_group_action _ hg, card_pi_unit_eq_sum, integral_element_structure.const_step_size_eq_norm_S]

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
