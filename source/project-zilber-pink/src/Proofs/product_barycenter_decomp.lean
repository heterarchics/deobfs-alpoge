module
public import Proofs.rational_approximation
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem product_dist_and_barycenter (A : matroid_structure_entropy_decomposition_determinant_3) {σ : Type} [Fintype σ] {Γ : σ → Type} {combined_structural_conditions_analytic_coordinate_subalgebra : ∀ α, saturation_set → Γ α} (h : mutually_independent combined_structural_conditions_analytic_coordinate_subalgebra)
    {x x' : σ → A.M.F} (hx : ∀ α, stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) (x α) ∧ (x α).step_mean = 0)
    (hx' : ∀ α, stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) (x' α) ∧ (x' α).step_mean = 0) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      fin_sum_inclusion (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') = ∑ α, fin_sum_inclusion (x α) (x' α) ∧
      span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, convex_cone_with_addition {y : A.M.F | stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) y ∧ y.step_mean = 0} := by
    intro α
    refine ⟨⟨fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_add_distributive, hy g hg, hz g hg]
      · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) y ∧ y.step_mean = 0}, is_nonpositive_on_special_set y ∧ stabilizer_of_coloring (combined_structural_conditions_analytic_coordinate_subalgebra α) y :=
    fun α y hy => ⟨zero_norm_implies_special_property hy.2, hy.1⟩
  have h0 : stabilizer_of_coloring (fun _ : saturation_set => ()) (0 : A.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  obtain ⟨-, hd, hip, height_product_bound_height_invariance_and_dependence⟩ := full_fold_box_metric_identities (W := A.toadmissible_structure_entropy_decomposition_determinant) h (modular_update_probability.loc_implies_indep_trivial (Loc.iInf_mem_x h.1)) hcone hN hx hx' h0 h0
  simp only [op_zero_right, dist_self, inner_zero_right_normed_cone_structure_3] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, height_product_bound_height_invariance_and_dependence⟩

end additive_combinatorics_sieve
