module
public import Proofs.galois_action_preservation
public import Proofs.galois_bilinear_decomposition
public import Proofs.trace_basis_repr_formula
public import Proofs.block_diag_submodule_rank

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_sum_meet_formula (S T : h.W.M.Sub Unit) :
    finite_strict_complete_distance.theta_log_map ((h.e Unit S).pair_map_from_product (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, finite_strict_complete_distance.theta_log_map (S ⊓ h.p_adic_main_theorem σ Unit T) := by
  classical
  have is_unit_preserved_under_ring_map : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.map, group_action_mul_compat_group_action_lie_algebra, Submodule.map_comp]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [matroid_structure_entropy_decomposition_determinant_4.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).pair_map_from_product (h.e Unit T)).map (trace_dual_basis_galois_matrices.scaled_length h.b) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.p_adic_main_theorem σ Unit T) := by
    refine le_antisymm (trace_dual_basis_galois_matrices.galois_orbit_intersection_bound h S T) ?_
    calc (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.p_adic_main_theorem σ Unit T))
        = ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.p_adic_main_theorem σ Unit T)).map
            (trace_dual_basis_galois_matrices.trace_dual_matrix h.b)).map (trace_dual_basis_galois_matrices.scaled_length h.b) := by
          rw [is_unit_preserved_under_ring_map, trace_dual_basis_galois_matrices.trace_matrix_right_inverse, house_one_le_one_house_function_and_theta_polynomials]
      _ ≤ _ := hmono _ (trace_dual_basis_galois_matrices.intersection_map_bound h S T)
  rw [← galois_correspondence_rank.rank_map_eq_of_right_inverse (trace_dual_basis_galois_matrices.trace_matrix_left_inverse h.b) ((h.e Unit S).pair_map_from_product (h.e Unit T)), heq,
    finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.log_cubed_map _

end additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
