module
public import Proofs.convex_sum_pairing_bounds
public import Proofs.rational_approximation_projection
import Proofs.probabilistic_independence_bounds_4
import Proofs.admissible_density_projection
import Proofs.joint_measure_shifts
import Proofs.step_function_integration
import Proofs.finset_sum_cone_lemmas
import Proofs.good_regime_eventual_bounds
import Proofs.conditional_expectation
import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3)

def zero_valued_set {Γ : Type} (Z : product_finite_type → Γ) : Set A.M.F := {x | stabilizer_of_coloring Z x ∧ x.step_mean = 0}

theorem admissible_set_property {Γ : Type} (Z : product_finite_type → Γ) : convex_cone_with_addition (zero_valued_set A Z) := by
  refine ⟨⟨filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩, fun c x hx => ⟨sieve_projection_bounds.scalar_mul_preserves_vanishing hx.1 c, ?_⟩,
    fun x hx y hy => ⟨sieve_projection_bounds.indep_add_mem hx.1 hy.1, ?_⟩⟩
  · rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx.2, mul_zero]
  · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx.2, hy.2, add_zero]

theorem product_dist_and_shift {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k} (hX : mutually_independent set_mapped_x)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ zero_valued_set A (set_mapped_x k)) (hx' : ∀ k, x' k ∈ zero_valued_set A (set_mapped_x k)) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := full_fold_box_metric_identities (W := A.toadmissible_structure_entropy_decomposition_determinant) (Z' := fun _ : product_finite_type => ()) hX
    (modular_update_probability.indep_trivial (Loc.iInf_mem_x hX.1)) (fun k => admissible_set_property A (set_mapped_x k))
    (fun k y hy => ⟨zero_norm_implies_special_property hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _)
  refine ⟨?_, hb⟩
  simpa using hd

end additive_combinatorics_sieve
