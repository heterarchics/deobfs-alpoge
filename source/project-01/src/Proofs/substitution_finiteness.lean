import Proofs.homogeneous_substitution_finiteness
import Proofs.finite_ideal_witness
import Proofs.field_localization_extension

noncomputable section

open MvPolynomial

namespace derivation_frame_existence

theorem substitution_identities_imply_finite_homogeneous_property : subst_operational_identities → valuation_substitution_finiteness_property → finite_homogeneous_substitution_property_derivation_frame_existence_3 := fun pointwise_subset_of_family_eq st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, moment_generating_function, hj⟩ := field_torsion_bound.field T
  obtain ⟨S, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := finite_witness_polynomial_ideals.exp_linear_map (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : bounded_multi_indices n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → ramification_condition_ramification_uniformization O (degree_bounded_polynomial y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (degree_bounded_polynomial y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG sum_is_type_fn => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : bounded_multi_indices n d → F, degree_bounded_polynomial y = map j G := ⟨_, finite_witness_polynomial_ideals.eval_2 (hG.map j)⟩
  obtain ⟨q, split_matrix_action, a, a'⟩ := main_theorem_chain_2_main_implication_chains F y
  obtain ⟨γ, h⟩ := hs q split_matrix_action y (fun O hO => (hj O hO).elim fun i block_index_injection =>
    ⟨map i G, by rw [map_map, block_index_injection, e], ((pointwise_subset_of_family_eq n _ G).2.2.2.2.2.1 _ i).2.2.2.2 sum_is_type_fn⟩) a a'
  rw [e, map_map, moment_generating_function] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 split_matrix_action, h⟩⟩

end derivation_frame_existence
