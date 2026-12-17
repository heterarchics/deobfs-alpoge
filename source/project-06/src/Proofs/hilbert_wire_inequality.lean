module
public import Proofs.hilbert_wire_inequality_2
import all Proofs.frobenius_lift_filtration

@[expose] public section

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem hilbert_wire_inequality_holds : hilbert_wire_inequality := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := base_case_degree_one_graded_ideal_witt_constructions h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_delta_le_gamma.trans_le hN), weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (iterated_max_product S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (iterated_max_product S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := base_case_degree_one_graded_ideal_witt_constructions h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_delta_le_gamma.trans_le hN)), weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have linear_le_tower : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := single_variable_degree_reduction linear_le_tower hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, k_nonneg, hS'⟩ := weighted_degree_support.decrease_exponent_preserves_bounds h0 linear_le_tower hS
    obtain ⟨h, δ, hh, hδ, height_discriminant, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' k_nonneg hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right height_discriminant, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← frobenius_lift_composes_with_algebra_map hle k_nonneg h, h2]
    exact membership_level_subadditivity hD (frobenius_lift_preserves_filtration hle hb)

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
