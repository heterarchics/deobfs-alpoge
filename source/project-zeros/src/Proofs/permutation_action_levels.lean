module

public import Proofs.witt_vector_shift
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.zmod_embedding_constructions
public import Proofs.matroid_filtration_valuation
public import Proofs.finitely_generated_submodule
public import Proofs.step_function_symmetry

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace permutation_action_level_transfer

variable {p : ℕ} {m : ℕ} {s : transfer_structure_congruence p m} {i : ℕ}

theorem swap_coefficient_identity (hs : permutation_action_condition s i) (l : ℕ) : probabilistic_independence_bounds.no_bad_pair_up_to_r s l = probabilistic_independence_bounds.no_bad_pair_up_to_r 1 (Equiv.swap 0 i l) := by
  simp only [probabilistic_independence_bounds.no_bad_pair_up_to_r, hs l]
  rfl

theorem action_on_generator (hs : permutation_action_condition s i) : s.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_level_identity (hs : permutation_action_condition s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (swap_coefficient_identity hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [swap_coefficient_identity hs, Equiv.swap_apply_self]

theorem prime_level_transfer [Fact p.Prime] (hs : permutation_action_condition s i) {N : cost_structure p m} (h : condition_at_index 1 0 N) : condition_at_index 1 i (cyclic_permutation s N) := by
  have quotient_shifted_product := h.cyclic_permutation s
  rw [mul_one] at quotient_shifted_product
  unfold condition_at_index at quotient_shifted_product ⊢
  rw [hyp_level_identity hs, swap_coefficient_identity hs, Equiv.swap_apply_left] at quotient_shifted_product
  exact quotient_shifted_product

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem action_compatibility_with_homomorphism (g : transfer_structure_congruence p m) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (x : Ω.F) :
    transported_element h (X.a g • x) = transported_element ((X.act.hom_is_group_hom g).comp h) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem over_level_action (hs : permutation_action_condition s i) {y : Ω.F} (hy : X.Over {N | condition_at_index 1 0 N} y) :
    X.Over {N | condition_at_index 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [action_compatibility_with_homomorphism]
  refine hy M _ _ n fun N hN => ?_
  rw [← action_compatibility_with_homomorphism, X.zeta_mul_action s (condition_at_index.implies_module_map_teichmuller_5 hN)]
  exact hn _ (prime_level_transfer hs hN)

end permutation_action_level_transfer

open permutation_action_level_transfer in
theorem sub_namespace_export : permutation_action_level_transfer := by
  intro p _ m Ω κ X Λ s i v j hs cons_le_sum_pairs tendsto_v boolean_component_weight hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j cons_le_sum_pairs tendsto_v boolean_component_weight hj hs
  refine ⟨fix ▸ over_level_action hs (Λ.line_condition v j cons_le_sum_pairs boolean_component_weight hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_add_modular v j cons_le_sum_pairs boolean_component_weight hj)
  simp only [val_preserving_equiv_subgroup.smul_dist_add] at law
  rwa [fix, X.zeta_mul_action s (.inl (is_fg_module_map_teichmuller_3 (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))),
    X.zeta_mul_action s (.inl (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m))), g_fixes_shifted_a, map_span_eq_span_image, Set.image_singleton,
    action_on_generator hs] at law

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
