module

public import Proofs.ultrafilter_limit_entropy
import Proofs.additive_dominating_function
import Proofs.block_diagonal_weight_bound
import Proofs.height_entropy_comparison

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open section_bundle_quotient in
theorem diagonal_existence (I : Finset Nat_index_type) (E : Finset ℝ) (J : functional_on_states_type Nat_index_type) (bound_add_diophantine_approximation_bounds_7 : additivity_of_f_on_disjoint_structures I E J)
    (hdiag : f_of_weighted_construction_equals_sum I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → functional_on_states_type Nat_index_type)
    (hq : ∀ ℓ ∈ P, all_properties_bundle I E (q ℓ) J ℓ ∧ subadditivity_indexed_norm_entropy_fiber_2 I E (q ℓ) ∧ doubling_self_join I E (q ℓ)) (h_nonzero_points_sum : approximation_property_with_delta I E J P q) :
    ∃ Δ : ℕ → functional_on_states_type Nat_index_type, (∀ ℓ ∈ P, all_properties_bundle I E (Δ ℓ) J ℓ ∧ additivity_of_f_on_disjoint_structures I E (Δ ℓ) ∧ f_of_weighted_construction_equals_sum I E (Δ ℓ)) ∧
      approximation_property_with_delta I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, monotone_under_isomorphism I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have main_theorem_assembly_3 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → path_2 Nat_index_type} (hx : ∀ j, modular_action_structure I E (x j)) (β : ρ → ℝ),
      (section_bundle_quotient.mk_word (satisfies_of_family hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        weight_bound_add_submonoid bound_add_diophantine_approximation_bounds_7 hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨satisfies_of_family hx β⟩, rfl, hW ▸ bound_for_scaled_sum hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (satisfies_of_family hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := exists_additive_dominating_function_exact (B := weight_bound_add_submonoid bound_add_diophantine_approximation_bounds_7 hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => eval_on_quotient (q ℓ))
    (fun ℓ a b => a.is_unit_of_is_unit_submodule fun hs => b.is_unit_of_is_unit_submodule fun ht => by
      rw [add_mk_quotient, eval_mk_quotient_eq (hmono ℓ), eval_mk_quotient_eq (hmono ℓ), eval_mk_quotient_eq (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.is_unit_of_is_unit_submodule fun hs => by
      rw [add_mk_quotient, eval_mk_quotient_eq (hmono ℓ), eval_mk_quotient_eq (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.is_unit_of_is_unit_submodule fun hs => by
      obtain ⟨x, β, hx, h⟩ := section_bundle_quotient.height_equality_existence hs
      exact ⟨_, _, (main_theorem_assembly_3 hx β).1, fun ℓ => (eval_mk_quotient_eq (hmono ℓ) _).trans_le ((main_theorem_assembly_3 hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (weight_bound_iff_log_bound.1 h_nonzero_points_sum _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [eval_mk_quotient_eq (hmono ℓ)])
  let D' : ℕ → local_data_structure_local_embedding_approximation_2 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => reconstruct_function_from_quotient (D' ℓ), fun ℓ hℓ => ?_, weight_bound_iff_log_bound.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨entropy_is_quasi_additive (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, additive_map_yields_height_function _, fun x β hx => ?_⟩
    refine (eval_eq_delta_of_section _ (satisfies_of_family hx β)).trans (weighted_avg_equality_implies_pointwise hw (fun ℓ => ?_) (hB _ (main_theorem_assembly_3 hx β).1) _)
    rw [← eval_eq_delta_of_section (D ℓ) (satisfies_of_family hx β)]
    exact (entropy_le_q (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (satisfies_of_family hx β)).trans ((main_theorem_assembly_3 hx β).2 ℓ)
  · refine (hB (section_bundle_quotient.mk_word hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, eval_eq_delta_of_section _ hs]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
