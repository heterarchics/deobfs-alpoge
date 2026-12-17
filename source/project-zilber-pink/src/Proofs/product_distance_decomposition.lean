module
public import Proofs.covering_contraction_bounds
public import Proofs.quotient_seminorm_projection
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem product_dist_and_barycenter (h : masking_structure L) {σ : Type} [Fintype σ] {Γ : σ → Type} {combined_structural_conditions_analytic_coordinate_subalgebra : ∀ α, saturation_set → Γ α} (hI : mutually_independent combined_structural_conditions_analytic_coordinate_subalgebra)
    {x x' : σ → h.W.M.F} (hx : ∀ α, stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) (x α) ∧ is_nonpositive_on_special_set (x α))
    (hx' : ∀ α, stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) (x' α) ∧ is_nonpositive_on_special_set (x' α)) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      fin_sum_inclusion (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') = ∑ α, fin_sum_inclusion (x α) (x' α) ∧
      span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.is_dense_field_ext
  have hcone : ∀ α, convex_cone_with_addition {y : h.W.M.F | stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) y ∧ is_nonpositive_on_special_set y} := by
    intro α
    refine ⟨⟨fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.norm_add_nonneg_smul.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.norm_add_nonneg_smul.2.1 y z hm hz'⟩
      rw [smul_add_distributive, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) y ∧ is_nonpositive_on_special_set y}, is_nonpositive_on_special_set y ∧ stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : stabilizer_of_coloring (fun _ : saturation_set => ()) (0 : h.W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  obtain ⟨-, hd, hip, height_product_bound_height_invariance_and_dependence⟩ := full_fold_box_metric_identities (W := h.W) hI (modular_update_probability.loc_implies_indep_trivial (Loc.iInf_mem_x hI.1)) hcone hN hx hx' h0 h0
  simp only [op_zero_right, dist_self, inner_zero_right_normed_cone_structure_3] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, height_product_bound_height_invariance_and_dependence⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
