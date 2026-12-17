import Proofs.witt_vector_basis_decomp

open Filter
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace exists_straight_line

def swap_index_linear_equiv (p m i : ℕ) : localization_at_prime_derivation_existence_localization p m ≃ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swap_equiv_on_basis (p m i l : ℕ) : swap_index_linear_equiv p m i (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap 0 i l) := by
  simp [swap_index_linear_equiv, single_finsupp_probabilistic_independence_bounds]

theorem swap_equiv_in_group (p m i : ℕ) : swap_index_linear_equiv p m i ∈ transfer_structure_congruence p m := by
  show ∀ᶠ n in atTop, swap_index_linear_equiv p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swap_equiv_on_basis p m i n
  simpa [single_finsupp_probabilistic_independence_bounds, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end exists_straight_line

open exists_straight_line in
theorem opaque_exists_straight_line : exists_straight_line := fun p _ m i =>
  ⟨⟨swap_index_linear_equiv p m i, swap_equiv_in_group p m i⟩, fun l => swap_equiv_on_basis p m i l⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
