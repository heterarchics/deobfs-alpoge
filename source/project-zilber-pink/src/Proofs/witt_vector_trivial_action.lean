import Proofs.witt_vector_point_relation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace g_fixes_vanishing_shifts

variable {p m : ℕ}

theorem g_fixes_a_when_a_vanishes {g : transfer_structure_congruence p m} {i : ℕ} {a : localization_at_prime_derivation_existence_localization p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : permutation_action_condition g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_last_bound_4 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • single_finsupp_probabilistic_independence_bounds (p := p) (j := m) l := by simp [single_finsupp_probabilistic_independence_bounds]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_last_bound_4 hli]

theorem g_fixes_shifted_a {g : transfer_structure_congruence p m} {i : ℕ} {a : localization_at_prime_derivation_existence_localization p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : permutation_action_condition g i) (j : ℕ) :
    map_submodule_by_linear g (height_inv_real_le_two a j) = height_inv_real_le_two a j := by
  rw [map_submodule_by_linear, height_inv_real_le_two, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, g_fixes_a_when_a_vanishes h0 hi hg]

end g_fixes_vanishing_shifts

theorem statement_witt_vector_advanced_properties : g_fixes_vanishing_shifts := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zeta_mul_action g (Or.inl (is_fg_module_map_teichmuller_3 a j)), g_fixes_vanishing_shifts.g_fixes_shifted_a h0 hi hg]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
