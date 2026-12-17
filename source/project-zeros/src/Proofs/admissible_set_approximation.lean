module
public import Proofs.convex_sum_pairing_bounds
public import Proofs.covering_contraction
public import Proofs.rat_approximation_structure
import Proofs.quotient_seminorm_projection
import Proofs.probabilistic_independence_bounds_4
import Proofs.convex_finsum_properties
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
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def zero_valued_set {Γ : Type} (Z : product_finite_type → Γ) : Set h.W.M.F := {x | stabilizer_of_coloring Z x ∧ is_nonpositive_on_special_set x}

theorem admissible_set_property {Γ : Type} (Z : product_finite_type → Γ) : convex_cone_with_addition (zero_valued_set h Z) := by
  refine ⟨⟨filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z, convex_finset_sum_and_digit_independence.zero_is_in_cone⟩, fun c x hx => ⟨sieve_projection_bounds.scalar_mul_preserves_vanishing hx.1 c,
    h.norm_add_nonneg_smul.2.2 c x hx.2⟩, fun x hx y hy => ⟨sieve_projection_bounds.indep_add_mem hx.1 hy.1, h.norm_add_nonneg_smul.2.1 x y hx.2 hy.2⟩⟩

theorem product_dist_and_shift {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k} (hX : mutually_independent set_mapped_x)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ zero_valued_set h (set_mapped_x k)) (hx' : ∀ k, x' k ∈ zero_valued_set h (set_mapped_x k)) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.is_dense_field_ext
  obtain ⟨-, hd, -, hb⟩ := full_fold_box_metric_identities (W := h.W) (Z' := fun _ : product_finite_type => ()) hX
    (modular_update_probability.indep_trivial (Loc.iInf_mem_x hX.1)) (fun k => admissible_set_property h (set_mapped_x k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _)
  refine ⟨?_, hb⟩
  simpa using hd

end additive_combinatorics_sieve.Field.field_galois_approximation
