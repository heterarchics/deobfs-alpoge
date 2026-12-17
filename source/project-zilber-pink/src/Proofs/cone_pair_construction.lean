module
public import Proofs.cone_upper_lower_sums
public import Proofs.cone_relation_decomposition
import Proofs.finset_sum_pair_ops
import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def pair_cone_construction (E₁ E₂ : saturation_set → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : saturation_set → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![one_point_linear_combo E₁ E₂ s, one_point_swap_combo E₁ E₂ s] α ω

theorem pair_cone_preserves_property (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) : proper_analytic_action_data (pair_cone_construction E₁ E₂ s) :=
  equidistributed_pair_iff.2 (single_update_comb_eq hE s).1

theorem pair_cone_relation (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    measurable_wrt (pair_cone_construction E₁ E₂ s) (pair_height_add E₁ E₂) := by
  intro ω ω' h
  have h' := (single_update_comb_eq (p := p) hE s).2.1 ω ω' h
  simp only [pair_height_add, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem cone_eval_rewrite (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s = cone_module_from_family S n ![a, c] (pair_cone_construction E₁ E₂ s) := by
  rw [cone_module_from_family, modular_pair_constructions.fin2_sum_eq_binary_op]
  rfl

theorem pairwise_cone_property (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) : ∀ α, decreasing_truncated_sequence_prop n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem cone_eval_properties (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    is_nonpositive_on_special_set (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) ∧ stabilizer_of_coloring (pair_height_add E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := by
  rw [cone_eval_rewrite]
  exact ⟨(transform_preserves_validity S (pairwise_cone_property ha hc)).valid_implies_well_formed _ (pair_cone_preserves_property hE s),
    (transform_output_property S (pairwise_cone_property ha hc) (pair_cone_preserves_property hE s)).mono (pair_cone_relation hE s)⟩

omit [W.IsDense] in
theorem cone_property_additive {b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, twisted_section, az⟩ := ha
  obtain ⟨main_result_diagonalization_polynomial_relations, ⟨B, hB⟩, mul_e2_eq_self, fin2_to_int_embedding⟩ := hb
  refine ⟨fun m => (am m).add (main_result_diagonalization_polynomial_relations m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (twisted_section m μ) (mul_e2_eq_self m μ), fun m hm => ?_⟩
  simp [az m hm, fin2_to_int_embedding m hm]

omit [W.IsDense] in
theorem self_inner_product (x : W.M.F) : fin_sum_inclusion x x = p_adic_norm_formula x ^ 2 := by
  simp [fin_sum_inclusion]

theorem distance_formula_cone_pair_construction_and_distance (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (ha' : decreasing_truncated_sequence_prop n a') (hc' : decreasing_truncated_sequence_prop n c')
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ s) ^ 2 = defect_log p n a a' + defect_log p n c c' := by
  rw [cone_eval_rewrite, cone_eval_rewrite,
    transform_distance_formula_cone_evaluation_decomposition S (pairwise_cone_property ha hc) (pairwise_cone_property ha' hc') (pair_cone_preserves_property hE s), Fin.sum_univ_two]
  rfl

theorem norm_squared_formula_cone_pair_construction_and_distance (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) ^ 2 = inner_product_of_Z_up p n a a + inner_product_of_Z_up p n c c := by
  rw [← self_inner_product, cone_eval_rewrite, transform_inner_product_formula S (pairwise_cone_property ha hc) (pairwise_cone_property ha hc) (pair_cone_preserves_property hE s),
    Fin.sum_univ_two]
  rfl

theorem cone_map_smul (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (t : ℝ≥0) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (s : OnePoint (ZMod p)) : cone_construction_cone_evaluation_decomposition_2 S n (t • a) (t • c) E₁ E₂ s = t • cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s := by
  rw [cone_eval_rewrite, cone_eval_rewrite, ← smul_rational_approximation_construction S (pairwise_cone_property ha hc) t (pair_cone_preserves_property hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem cone_map_congr (ha : ∀ i, ∀ μ ∈ support_interval p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ support_interval p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s = cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ s := by
  unfold cone_construction_cone_evaluation_decomposition_2
  rw [cone_eq_of_coefficients_agree S ha, cone_eq_of_coefficients_agree S hc]

end additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations
