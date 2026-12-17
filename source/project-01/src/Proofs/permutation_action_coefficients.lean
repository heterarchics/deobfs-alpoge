import Proofs.witt_vector_basis_decomp

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace permutation_action_level_transfer

variable {p : ℕ} {m : ℕ} {s : transfer_structure_congruence p m} {i : ℕ}

theorem swap_coefficient_identity (hs : permutation_action_condition s i) (l : ℕ) : probabilistic_independence_bounds.adjugate_matrix_from_b s l = probabilistic_independence_bounds.adjugate_matrix_from_b 1 (Equiv.swap 0 i l) := by
  simp only [probabilistic_independence_bounds.adjugate_matrix_from_b, hs l]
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

theorem prime_level_transfer [Fact p.Prime] (hs : permutation_action_condition s i) {N : cost_structure p m} (h : condition_at_index 1 0 N) : condition_at_index 1 i (sigma_fst_is_type_fn s N) := by
  have indicator_weighted_sum_circuit_complexity_encoding := h.sigma_fst_is_type_fn s
  rw [mul_one] at indicator_weighted_sum_circuit_complexity_encoding
  unfold condition_at_index at indicator_weighted_sum_circuit_complexity_encoding ⊢
  rw [hyp_level_identity hs, swap_coefficient_identity hs, Equiv.swap_apply_left] at indicator_weighted_sum_circuit_complexity_encoding
  exact indicator_weighted_sum_circuit_complexity_encoding

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem action_compatibility_with_homomorphism (g : transfer_structure_congruence p m) {M : finite_strict_complete_distance.{0} (alg_closure p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (x : Ω.F) :
    map_field_element h (X.a g • x) = map_field_element ((X.act.hom_is_group_hom g).comp h) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem over_level_action (hs : permutation_action_condition s i) {y : Ω.F} (hy : X.Over {N | condition_at_index 1 0 N} y) :
    X.Over {N | condition_at_index 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [action_compatibility_with_homomorphism]
  refine hy M _ _ n fun N hN => ?_
  rw [← action_compatibility_with_homomorphism, X.action_on_zeta_equiv s (condition_at_index.implies_module_map_teichmuller_3 hN)]
  exact hn _ (prime_level_transfer hs hN)

end permutation_action_level_transfer

open permutation_action_level_transfer in
theorem sub_namespace_export : permutation_action_level_transfer := by
  intro p _ m Ω κ X Λ s i v j hs cons_le_sum_pairs tendsto_v ratio_le_sum_cross hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j cons_le_sum_pairs tendsto_v ratio_le_sum_cross hj hs
  refine ⟨fix ▸ over_level_action hs (Λ.line_condition v j cons_le_sum_pairs ratio_le_sum_cross hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_add_lattice v j cons_le_sum_pairs ratio_le_sum_cross hj)
  simp only [val_preserving_equiv_subgroup.smul_sup_2] at law
  rwa [fix, X.action_on_zeta_equiv s (.inl (component_is_fg (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))),
    X.action_on_zeta_equiv s (.inl (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m))), g_fixes_shifted_a, map_preserves_span_module_map_teichmuller, Set.image_singleton,
    action_on_generator hs] at law

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
