module

public import Proofs.approximation_limit_structure
import Proofs.subadditive_hom_extension
import Proofs.matrix_weight_decomposition
import Proofs.state_inequality_invariance

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open section_bundle_quotient in
theorem exists_diagonal_extension (I : Finset Nat_index_type) (E : Finset ℝ) (J : functional_on_states_type Nat_index_type) (bound_add_diophantine_approximation_bounds_7 : f_additivity I E J)
    (hdiag : f_of_weighted_construction_equals_sum I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → functional_on_states_type Nat_index_type)
    (hq : ∀ ℓ ∈ P, all_properties_bundle I E (q ℓ) J ℓ ∧ f_subadditivity I E (q ℓ) ∧ doubling_self_join I E (q ℓ))
    (h_nonzero_points_sum : approximation_property_with_delta I E J P q) :
    ∃ Δ : ℕ → functional_on_states_type Nat_index_type, (∀ ℓ ∈ P, all_properties_bundle I E (Δ ℓ) J ℓ ∧ f_additivity I E (Δ ℓ) ∧ f_of_weighted_construction_equals_sum I E (Δ ℓ)) ∧
      approximation_property_with_delta I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, matrix_reduction_property I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := additive_homomorphism_from_exact_subadditive (B := add_submonoid_from_weight_function bound_add_diophantine_approximation_bounds_7 hdiag W) hw
    (fun ℓ => eval_on_quotient (q ℓ))
    (fun ℓ a b => a.lift_equiv fun hs => b.lift_equiv fun hs' => by
      simpa only [multiset_sum_additivity, additive_hom_multiset_sum (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.lift_equiv fun hs => by
      simpa only [multiset_sum_additivity, additive_hom_multiset_sum (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.lift_equiv fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := section_bundle_quotient.decomposition_below_low hs
      refine ⟨section_bundle_quotient.zmod_char_group_homomorphism (indexed_family_preserves_Q hx β), ∑ j, β j,
        ⟨⟨indexed_family_preserves_Q hx β⟩, rfl, weighted_linear_combination_weight_bound hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [additive_hom_multiset_sum (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (indexed_family_preserves_Q hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (weight_condition_characterization.1 h_nonzero_points_sum a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [additive_hom_multiset_sum (hm ℓ ℓ.2)])))
  let D' : ℕ → local_data_structure_local_embedding_approximation_2 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, projection_pair_data (eval_on_quotient (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : approximation_property_with_delta I E J P fun ℓ => reconstruct_function_from_quotient (D' ℓ) := weight_condition_characterization.2 fun s hs r hr =>
    (hB (section_bundle_quotient.zmod_char_group_homomorphism hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [additive_map_multiset_sum _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * reconstruct_function_from_quotient (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨delta_inherits_property (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, additive_character_yields_valid_function _,
    fun x β hx => ?_⟩, hS⟩
  have hd := indexed_family_preserves_Q hx β
  refine weighted_average_equality hw (t := fun ℓ : P => reconstruct_function_from_quotient (D' ℓ) (zeta_measure_structure.sup_of_scaled_elements x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((delta_bounded_by_q (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (weight_condition_characterization.1 hS _ hd (W * ∑ j, β j) (hW ▸ weighted_linear_combination_weight_bound hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
