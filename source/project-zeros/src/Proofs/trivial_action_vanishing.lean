module

public import Proofs.witt_vector_decomposition
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace g_fixes_vanishing_shifts

variable {p m : ℕ}

theorem g_fixes_a_when_a_vanishes {g : transfer_structure_congruence p m} {i : ℕ} {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : permutation_action_condition g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_last_bound_3 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • single_finsupp_probabilistic_independence_bounds (p := p) (j := m) l := by simp [single_finsupp_probabilistic_independence_bounds]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_last_bound_3 hli]

theorem g_fixes_shifted_a {g : transfer_structure_congruence p m} {i : ℕ} {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : permutation_action_condition g i) (j : ℕ) :
    cyclic_permutation g (span_scaled_element a j) = span_scaled_element a j := by
  rw [cyclic_permutation, span_scaled_element, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, g_fixes_a_when_a_vanishes h0 hi hg]

end g_fixes_vanishing_shifts

theorem statement_witt_vector_advanced_properties : g_fixes_vanishing_shifts := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zeta_mul_action g (Or.inl (is_fg_module_map_teichmuller_3 a j)), g_fixes_vanishing_shifts.g_fixes_shifted_a h0 hi hg]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
