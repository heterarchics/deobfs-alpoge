module

public import Proofs.winding_number_lattice

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

private theorem constant_tuple_evaluation (q : ℕ) (x : Fin (q + 1) → M.W) : base_tag_true M.W (mv_polynomial_var_image K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [mulVec_apply_x, mv_polynomial_var_image]

private theorem trunc_decomposition (q : ℕ) : mv_polynomial_var_image K (q + 1) 0 = mv_polynomial_var_image K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, mv_polynomial_var_image, trunc, eq_comm]

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem basis_step_inequality (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.bounded_function_def g (q + 1) X ≤
    finite_strict_complete_distance.neg_log (M := M) (𝔟.ef (matrix_to_pair g) ⊓ X 0) + 𝔟.bounded_function_def g q fun i => X (i + 1) := by
  have lead : (𝔟.truncation_submodule g (q + 1)).map (mv_polynomial_var_image K (q + 1) 0) = 𝔟.ef (matrix_to_pair g) := by
    rw [trunc_decomposition, ← Sub.map_map_composition_hahn_series_coefficients_and_embeddings, 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_2 hg (by omega), 𝔟.basis_map_one_eq hg]
  have epsilon_index := 𝔟.bounded_function_bot_shift hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at epsilon_index
  rw [← epsilon_index, bounded_function_def, finite_strict_complete_distance.entropy_map_add_comap (mv_polynomial_var_image K (q + 1) 0), bounded_function_def, inf_assoc]
  refine add_le_add (finite_strict_complete_distance.val_strictMono_2.monotone ((sub_map_inf_le _ _ _).trans (inf_le_inf lead.le ?_)))
    (finite_strict_complete_distance.val_strictMono_2.monotone (inf_le_inf_left _ fun x hx => (pi_sub_mem_iff _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [constant_tuple_evaluation]
    exact (pi_sub_mem_iff _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (pi_sub_mem_iff _ x).1 hx.1 i.succ) i
    exact constant_tuple_evaluation q x ▸ hx.2

theorem basis_sum_inequality (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.bounded_function_def g q X ≤ ∑ i : Fin q, finite_strict_complete_distance.neg_log (M := M) (𝔟.ef (matrix_to_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [bounded_function_zero_eq_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.basis_step_inequality hg q X).trans (add_le_add_right (ih _) _)

theorem intersection_dimension_equals_constant : finite_strict_complete_distance.neg_log (𝔟.ef (matrix_to_pair g)) = 𝔟.rank_in_subset := by
  simpa [bounded_function_def, pi_submodule_top_eq_top, 𝔟.basis_map_formula hg] using (𝔟.bounded_function_one_step hg fun _ => ⊤).symm

theorem basis_equality_under_trivial_chain (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.bounded_function_def g q X = ∑ i : Fin q, finite_strict_complete_distance.neg_log (M := M) (𝔟.ef (matrix_to_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [bounded_function_zero_eq_zero]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.bounded_function_bot_shift hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
    · simp [bounded_function_def, h, pi_submodule_top_eq_top, 𝔟.basis_map_formula hg, 𝔟.intersection_dimension_equals_constant hg]

theorem bilinear_form_bound_filtration_winding_number_lattice (z : M.F) (q : ℕ) : 𝔟.winding_number_def g z q ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.ef (matrix_to_pair g))) z * q := by
  have const : ∀ (y : M.F) a, (integral_element_structure.const (𝔟.ef (matrix_to_pair g))).integrand_def g q y a =
      ∑ i : Fin q, finite_strict_complete_distance.neg_log (M := M) (𝔟.ef (matrix_to_pair g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [integrand_def, bounded_function_def, const_theta_identity _ hg, pi_submodule_inf_eq_inf, rank_iSup_family]
  rw [← of_constant_sub hg, winding_number_integral_from_zero, winding_number_integral_from_zero]
  refine integral_mono (integrand_difference_integrable _ g q z 0) (integrand_difference_integrable _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.basis_sum_inequality hg q fun i => z.step (a - i))
    (𝔟.basis_equality_under_trivial_chain hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt h)

theorem evaluation_upper_bound_via_lattice_projection (z : M.F) : 𝔟.congruence_bound g z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.ef (matrix_to_pair g))) z := by
  refine le_of_tendsto (𝔟.winding_number_converges hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.bilinear_form_bound_filtration_winding_number_lattice hg z q)

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
