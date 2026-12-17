import Proofs.witt_vector_basis_decomp
import Proofs.witt_vector_ghost_map

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization single_finsupp_probabilistic_independence_bounds)

namespace finsupp_single_eq_smul_basis

theorem finsupp_single_eq_smul_basis_2 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : localization_at_prime_derivation_existence_localization p m) = a • single_finsupp_probabilistic_independence_bounds k := by
  simp [single_finsupp_probabilistic_independence_bounds, Finsupp.smul_single]

end finsupp_single_eq_smul_basis

open implication_prop_def finsupp_single_eq_smul_basis in
theorem holds_witt_vector_advanced_properties : finsupp_single_eq_smul_basis := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => witt_digit_list l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, witt_digit_list, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsupp_single_eq_smul_basis_2 l _⟩
  · intro l
    rw [witt_ghost_map_additive_on_flatmap, Finset.sum_map_toList w.support fun i => witt_vector_word_sum (witt_digit_list (m := m) i (t i) (m + 1))]
    simp only [witt_sum_of_digit_list _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
