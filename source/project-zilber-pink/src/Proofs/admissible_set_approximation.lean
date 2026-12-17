module
public import Proofs.convex_sum_rearrangement
public import Proofs.covering_contraction_bounds
public import Proofs.witt_vector_rat_approx
import Proofs.quotient_seminorm_projection
import Proofs.probabilistic_independence_bounds_5
import Proofs.convex_finsum_properties
import Proofs.admissible_density_projection
import Proofs.joint_measure_shifts
import Proofs.step_function_integration_2
import Proofs.finset_sum_cone_lemmas
import Proofs.good_regime_eventual_bounds
import Proofs.lipschitz_projection
import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def zero_valued_set {Γ : Type} (Z : saturation_set → Γ) : Set h.W.M.F := {x | stabilizer_of_coloring Z x ∧ is_nonpositive_on_special_set x}

theorem admissible_set_property {Γ : Type} (Z : saturation_set → Γ) : convex_cone_with_addition (zero_valued_set h Z) := by
  refine ⟨⟨chain_of_boxes.holds_for_zero_good_regime_eventual_bounds Z, convex_finset_sum_and_digit_independence.zero_is_in_cone⟩, fun c x hx => ⟨sieve_projection_bounds.measurable_smul_closed hx.1 c,
    h.norm_add_nonneg_smul.2.2 c x hx.2⟩, fun x hx y hy => ⟨sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds hx.1 hy.1, h.norm_add_nonneg_smul.2.1 x y hx.2 hy.2⟩⟩

theorem product_dist_and_shift {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, saturation_set → Γ k} (hX : mutually_independent set_mapped_x)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ zero_valued_set h (set_mapped_x k)) (hx' : ∀ k, x' k ∈ zero_valued_set h (set_mapped_x k)) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.is_dense_field_ext
  obtain ⟨-, hd, -, hb⟩ := full_fold_box_metric_identities (W := h.W) (Z' := fun _ : saturation_set => ()) hX
    (modular_update_probability.loc_implies_indep_trivial (Loc.iInf_mem_x hX.1)) (fun k => admissible_set_property h (set_mapped_x k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (chain_of_boxes.holds_for_zero_good_regime_eventual_bounds _) (chain_of_boxes.holds_for_zero_good_regime_eventual_bounds _)
  refine ⟨?_, hb⟩
  simpa using hd

end additive_combinatorics_sieve.Field.field_galois_approximation
