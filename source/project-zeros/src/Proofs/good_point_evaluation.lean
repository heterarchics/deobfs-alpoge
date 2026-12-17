module

public import Proofs.evaluation_subspace_matrix
public import Proofs.sl2_inverse_coefficients

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.zero_eval_trivial

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem zero_function_evaluation_at_one_is_zero {k : ℕ} (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) : subspace_measure_difference h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : evaluation_subspace h (fun _ => (0 : h.W.M.F)) 1 =
      matrix_step_filtration_foundations.singletons_iInf fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold evaluation_subspace
    congr 1
    funext p
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : full_subspace h E (fun _ => (0 : h.W.M.F)) 1 =
      matrix_step_filtration_foundations.singletons_iInf fun m : Fin (matrix_dim k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply matroid_structure_entropy_decomposition_determinant_4.Sub.ext
    intro x
    rw [full_subspace, combined_subspace, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_to_linear_map_mul_apply, hV, matrix_step_filtration_foundations.pi_mem_iff_forall, matrix_step_filtration_foundations.pi_mem_iff_forall]
    constructor
    · intro hx m
      split_ifs with hm
      · exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _
      · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x]
        funext u
        refine sl2_inverse_evaluation.coefficients_vanish_above_degree E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x] at h0
        have k_nonneg := congrFun h0 ()
        rw [mulVec_apply_x, Pi.zero_apply] at k_nonneg
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) k_nonneg
        split_ifs with h1
        · rw [sl2_inverse_evaluation.toF_product_vanishes_for_small_m E v _ rfl m' h1]
        · rw [sl2_inverse_evaluation.to_f_product_eval_at_high_index E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x]
        funext u
        rw [mulVec_apply_x]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [sl2_inverse_evaluation.toF_product_vanishes_for_small_m E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _
  have h_tendsto_3 : h.W.sub_module_closure_inductive (⊤ : h.W.M.Sub Unit) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen h.W.top_in
  have h_bound_103 : h.W.sub_module_closure_inductive (⊥ : h.W.M.Sub Unit) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit
  unfold subspace_measure_difference
  rw [hG, hV, h.height_sup_additivity_supremum_rank_additivity _ (fun m => by split_ifs; exacts [h_tendsto_3, h_bound_103]),
    h.height_sup_additivity_supremum_rank_additivity _ (fun p => by split_ifs; exacts [h_bound_103, h_tendsto_3])]
  simp only [apply_ite h.normalized_degree, h.height_top_submodule_zero, h.height_bot_submodule_zero, ite_self, Finset.sum_const_zero, sub_zero]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.zero_eval_trivial
