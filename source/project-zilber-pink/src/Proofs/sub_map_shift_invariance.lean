module
public import Proofs.vojta_integral_functional
public import Proofs.submodule_step_truncation
public import Proofs.submodule_filtration_interpolation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
namespace sub_map_shift_invariance_2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem sub_map_shift_invariance (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.antitone_word_structure E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (e + ∑ v, s v)) (sub_infimum E s (n + 1) (e + ∑ v, s v)) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) e) (sub_infimum E s n e) := by
  have he0 : 0 < e := by omega
  have valuation_bound_submodule_2 : 0 < e + ∑ v, s v := by omega
  have hc := filtration_interpolation.constructed_poly_coeff_zero_ne_zero E h₀ (s := s)
  apply le_antisymm
  · rw [← filtration_interpolation.step_operator_advances E h₀ hW n he, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro z hz
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at hz
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, action_composition_group_action_height_bounds_2, filtration_interpolation.matrix_determinant_decomposition, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [filtration_interpolation.pair_eval_at_zero valuation_bound_submodule_2, filtration_interpolation.polynomial_map_evaluation_at_zero _ he0 valuation_bound_submodule_2]
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨(filtration_interpolation.product_polynomial_from_edges E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, filtration_interpolation.pair_eval_at_zero he0]
      funext u
      simp
    · have hy := filtration_interpolation.filtration_step_backward E hW n p ((matrix_step_filtration_foundations.pi_mem_iff_forall _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e (filtration_interpolation.pair_eval E) p).coeff 0)
        (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (filtration_interpolation.submodule_containment E h₀ hW n he) hy)
      rw [filtration_interpolation.pair_eval_at_zero valuation_bound_submodule_2]
      convert hm using 1
      funext u
      simp [filtration_interpolation.coeff_scalar_family]
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
    have h1 := hx
    rw [← filtration_interpolation.sub_shift_identity E s n e] at h1
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨((filtration_interpolation.product_polynomial_from_edges E s).coeff 0)⁻¹ •
        multiplicative_action_instance h.W.M.W (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (filtration_interpolation.product_polynomial_from_edges E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 h1), ?_⟩
    rw [map_smul, filtration_interpolation.pair_eval_at_zero valuation_bound_submodule_2, filtration_interpolation.pair_eval_at_zero he0,
      filtration_interpolation.polynomial_map_evaluation_at_zero _ he0 valuation_bound_submodule_2]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end sub_map_shift_invariance_2
end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
