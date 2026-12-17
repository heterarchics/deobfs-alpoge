module
public import Proofs.convex_sum_rearrangement
public import Proofs.covering_contraction_bounds
public import Proofs.witt_vector_rat_approx
public import Proofs.quotient_seminorm_projection
import Proofs.probabilistic_independence_bounds_5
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
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, saturation_set → Γ k}

namespace constrained_set_product_distance

theorem nonempty_constrained_set {Γ' : Type} (Z : saturation_set → Γ') : convex_cone_with_addition {x : h.W.M.F | stabilizer_of_coloring Z x ∧ is_nonpositive_on_special_set x} := by
  refine ⟨⟨chain_of_boxes.holds_for_zero_good_regime_eventual_bounds Z, ?_⟩, fun c x hx => ⟨sieve_projection_bounds.measurable_smul_closed hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds hx.1 hy.1, h.toExt.norm_add_nonneg_smul.2.1 x y hx.2 hy.2⟩⟩
  exact (zero_iff_projection_zero (0 : h.W.M.F)).2 (by simpa using (h.toExt.quotient_map_is_additive_and_homogeneous 0 0 0 1).2.2.1)

theorem product_dist_and_add (hX : mutually_independent set_mapped_x) {x x' : κ → h.W.M.F} (hx : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x k) ∧ is_nonpositive_on_special_set (x k))
    (hx' : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x' k) ∧ is_nonpositive_on_special_set (x' k)) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ x' = span_of_finset_pairwise Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.is_dense_field_ext
  obtain ⟨-, hd, -, hb⟩ := full_fold_box_metric_identities (W := h.W) (Z' := fun _ : saturation_set => ()) hX
    (modular_update_probability.loc_implies_indep_trivial (Loc.iInf_mem_x hX.1)) (fun k => nonempty_constrained_set h (set_mapped_x k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (chain_of_boxes.holds_for_zero_good_regime_eventual_bounds _) (chain_of_boxes.holds_for_zero_good_regime_eventual_bounds _)
  exact ⟨by simpa using hd, hb⟩

end constrained_set_product_distance

open constrained_set_product_distance

theorem product_add_distributes (hX : mutually_independent set_mapped_x) (a b : κ → h.W.M.F) (ha : ∀ k, stabilizer_of_coloring (set_mapped_x k) (a k) ∧ is_nonpositive_on_special_set (a k))
    (hb : ∀ k, stabilizer_of_coloring (set_mapped_x k) (b k) ∧ is_nonpositive_on_special_set (b k)) :
    span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b = span_of_finset_pairwise Finset.univ fun k => a k ⊞₂ b k := by
  exact (product_dist_and_add h hX ha hb).2

theorem product_distance_squared (hX : mutually_independent set_mapped_x) (x x' : κ → h.W.M.F) (hx : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x k) ∧ is_nonpositive_on_special_set (x k))
    (hx' : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x' k) ∧ is_nonpositive_on_special_set (x' k)) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (product_dist_and_add h hX hx hx').1

theorem product_of_local_spaces {Δ : κ → Type} {V : ∀ k, saturation_set → Δ k} (hV : mutually_independent V) (hL : ∀ k, Loc (V k)) :
    span_of_finset_pairwise Finset.univ (fun k => gamma_condition h.W (V k)) = gamma_condition h.W (fun ω k => V k ω) := by
  rw [← scale_one_gives_second h.W hV hL]
  simp [convex_combination_probabilistic_independence_bounds_3]

end additive_combinatorics_sieve.Field.field_galois_approximation
