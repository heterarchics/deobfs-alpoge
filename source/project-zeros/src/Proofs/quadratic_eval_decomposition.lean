module

public import Proofs.mollifier_step_functions
public import Proofs.zeta_frobenius_convergence
public import Proofs.kernel_equivariance_local
import Proofs.monotone_frobenius_valuation
import Proofs.finset_sum_pair_ops
import Proofs.vojta_zmod_two_decomposition
import Proofs.probabilistic_independence_bounds_4
import Proofs.independent_rename_partition
import Proofs.lattice_eval_orthogonal

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

theorem quadratic_decomposition_with_update {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : product_finite_type → Γ₁} {R : product_finite_type → Γ} {Z₀ : product_finite_type → Θ} (hT : Loc T) (hR : uniform_random_variable R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, stabilizer_of_coloring Z₀ (z v)) (h_torus : measurable_wrt T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p (insert w N) (Function.update z w (t • kernel_quotient_path_construction W T ⊞₂ t • kernel_quotient_path_construction W R)) s) ^ 2 =
      norm_from_origin (limit_of_frobenius_twists p (insert w N) (Function.update z w (t • kernel_quotient_path_construction W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, h_b_le_c_n, h_field_membership_2⟩ := uniform_random_variable.indep_implies_exists_basis hR hi.symm
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top W) (B.tag_negate W) := by
    show B.top W ⊞₂ B.tag_negate W = 0
    rw [op_commutativity]
    exact modular_pair_constructions.add_top_eq_zero B
  have hnN : is_nonpositive_on_special_set (B.top W) ∧ B.is_pull_family (B.top W) := ⟨(partition_block.apply_satisfies (W := W) B).1, (partition_block.top_tree_pullback_submodule (W := W) B).1⟩
  have h_tag_negate_prop : is_nonpositive_on_special_set (B.tag_negate W) ∧ B.is_pull_family (B.tag_negate W) := ⟨(partition_block.apply_satisfies (W := W) B).2, (partition_block.top_tree_pullback_submodule (W := W) B).2⟩
  have hnR : B.top W = kernel_quotient_path_construction W R := h_b_le_c_n.top
  have hoff : ∀ y : W.M.F, stabilizer_of_coloring Z₀ y →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) y ∧ inner_product_form (B.top W) y = 0 ∧ inner_product_form (B.tag_negate W) y = 0 :=
    fun y hy => orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t hnN h_tag_negate_prop (stabilizer_of_coloring.sqrt_2 hy h_field_membership_2)
  have galois_conj_points : stabilizer_of_coloring Z₀ (t • kernel_quotient_path_construction W T) := (fixed_set_of_cocycle_nonempty_closed Z₀).1.smul t _ ((W_Z_satisfies_predicate (W := W) hT).mono h_torus)
  have stabilizer_update : ∀ v ∈ insert w N, stabilizer_of_coloring Z₀ (Function.update z w (t • kernel_quotient_path_construction W T) v) := by
    intro v boolean_component_weight
    rcases eq_or_ne v w with rfl | h
    · simpa using galois_conj_points
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 boolean_component_weight).resolve_left h)
  have hk : ∀ v ∈ insert w N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) (Function.update z w (t • kernel_quotient_path_construction W T) v) :=
    fun v boolean_component_weight => (hoff _ (stabilizer_update v boolean_component_weight)).1
  have h_weyl_norm := sum_add_smul_eq (p := p) (N := insert w N) (z := Function.update z w (t • kernel_quotient_path_construction W T)) (s := s) h_le_two_s_minus_t hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v boolean_component_weight => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ boolean_component_weight) hw))]
    simp
  have jacobian_eq : limit_of_frobenius_twists p (insert w N) (Function.update z w (t • kernel_quotient_path_construction W T ⊞₂ t • kernel_quotient_path_construction W R)) s =
      limit_of_frobenius_twists p (insert w N) (fun v => Function.update z w (t • kernel_quotient_path_construction W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply sum_congr_probabilistic_independence_bounds
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : inner_product_form (limit_of_frobenius_twists p (insert w N) (Function.update z w (t • kernel_quotient_path_construction W T)) s) (B.top W) = 0 := by
    have hK := closeness_preserved_under_frobenius_sum (p := p) (N := insert w N) (z := Function.update z w (t • kernel_quotient_path_construction W T)) (s := s) h_le_two_s_minus_t hk
    have h1 := (h_le_two_s_minus_t.step_partition_characterization _).1 hK
    have hpos := sum_seminorm_le_seminorm_sum (p := p) (N := insert w N) (z := Function.update z w (t • kernel_quotient_path_construction W T)) (s := s) (B.top W)
    have h_diag_im_lower_bound := sum_seminorm_le_seminorm_sum (p := p) (N := insert w N) (z := Function.update z w (t • kernel_quotient_path_construction W T)) (s := s) (B.tag_negate W)
    have e1 : ∑ v ∈ insert w N, inner_product_form (Function.update z w (t • kernel_quotient_path_construction W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v boolean_component_weight => by rw [inner_symm_normed_cone_structure]; exact (hoff _ (stabilizer_update v boolean_component_weight)).2.1
    have e2 : ∑ v ∈ insert w N, inner_product_form (Function.update z w (t • kernel_quotient_path_construction W T) v) (B.tag_negate W) = 0 :=
      Finset.sum_eq_zero fun v boolean_component_weight => by rw [inner_symm_normed_cone_structure]; exact (hoff _ (stabilizer_update v boolean_component_weight)).2.2
    linarith
  rw [jacobian_eq, h_weyl_norm, hsum, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hip, mul_pow, hnR, norm_sq_W_eq_H hR.1]
  ring

end additive_combinatorics_sieve
