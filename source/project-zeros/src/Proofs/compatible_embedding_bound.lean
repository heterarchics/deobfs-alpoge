module

public import Proofs.quadratic_embedding_construction
public import Proofs.probabilistic_extension_pairing
import Proofs.submodule_invariance_lifting
import Proofs.matrix_submodule_rank

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem exists_compatible_embedding_probabilistic_independence_bounds (O : equivariant_module K (eventually_basis_fixing_subgroup p)) {ι : Type} (𝒢 : ι → full_equivalence_data O.a)
    (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_valuation_subring_3 : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O₁.a) (j : equivariant_morphism_structure h_valuation_subring_3.a O₁.a) (h_full_equiv : ι → full_equivalence_data h_valuation_subring_3.a),
      complementary_pair h_valuation_subring_3.a ∧ ∀ i, d.perm_preserves_agreement_sets (𝒢 i) ((h_full_equiv i).map_isometry_bounded_linear_combination_extremality_2 j) := by
  obtain ⟨O₁, d, hd, exists_orthogonal_nilpotent_element⟩ := separation_with_rank_stabilization O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).top_relation
  let map_step_bound_2 := fun i => (𝒢 i).map d (hd i)
  obtain ⟨h_valuation_subring_3, j, h_full_equiv, heqv, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hgen⟩ := refinement_of_generating_family O₁ map_step_bound_2
  refine ⟨O₁, h_valuation_subring_3, d, j, h_full_equiv, fun u hu => ?_, heqv⟩
  have hc k i : all_four_evals_vanish (map_step_bound_2 k) (map_step_bound_2 i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(relation_triple_preserved_under_embedding _ (hd i) h₁).1, (relation_triple_preserved_under_embedding _ (hd i) h₂).1, (relation_triple_preserved_under_embedding _ (hd i) h₃).1,
      (relation_triple_preserved_under_embedding _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.to_module_map g (j.to_module_map u) = j.to_module_map u := fun g => by rw [← j.morphism_equivariance, hu]
  obtain ⟨O', c, V', implies_hecke_eigenvec_and_sl2_triple_3, -⟩ := orbit_fixed_point_extension O₁ (j.to_module_map u) hV
  have sep_poly_cond := exists_orthogonal_nilpotent_element O' c fun i => (morphism_preserves_relations implies_hecke_eigenvec_and_sl2_triple_3 (hd i) fun t => fixed_point_satisfies_relation_at_zero
    (fun k => hc k i) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (u.step t)) fun g => congrArg (step_function_structure_entropy_decomposition_determinant.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := exists_hom_extending_rank_preserving_map (j.map_gen_x.trans c).tochain_transfer_class
    (𝒰 := {S | ∃ B, d.to_onnf_abbrev Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.map_top_is_top, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (finite_strict_complete_distance.monotone_in_subring
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : finite_strict_complete_distance.is_pow_of_succ (matrix_sup_submodule t fun i => c.to_onnf_abbrev Unit (d.to_onnf_abbrev Unit (B i))) =
        finite_strict_complete_distance.is_pow_of_succ (matrix_sup_submodule t fun i => d.to_onnf_abbrev Unit (B i)) := congrFun sep_poly_cond ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.is_pow_of_succ, matrix_sup_submodule, finite_strict_complete_distance.preserves_length.phi_app_iSup j.is_pow_of_succ]
      simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_smul_family]
  have hl : finite_strict_complete_distance.preserves_length φ := fun ι _ A => by rw [hφ]; exact (j.map_gen_x.trans c).length_preserved_by_graded ι A
  have e x : finite_strict_complete_distance.lift_filter_from_submodule φ (hl Unit) x = c.to_module_map (j.to_module_map x) := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [implies_hecke_eigenvec_and_sl2_triple_3.top_relation, implies_hecke_eigenvec_and_sl2_triple_3.transitive_via _]

set_option linter.unusedVariables false in
theorem approximation_structure_probabilistic_independence_bounds.transition_bound_inequality (hM : M.top_val = 1) (hc : complementary_pair a) {X : full_equivalence_data a} {ε ε' : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)
    (hΦ : Φ.descent_target_property ε) (Ψ : approximation_structure_probabilistic_independence_bounds X.global_map ε') :
    inner_product_form Φ.interleaved_element_construction (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.interleaved_element_construction) ≤ ε * norm_from_origin Ψ.interleaved_element_construction := by
  have hw := Ψ.action_fixes_Psi_component
  calc inner_product_form Φ.interleaved_element_construction (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.interleaved_element_construction)
      ≤ inner_product_form Φ.interleaved_element_construction (swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) Ψ.interleaved_element_construction) := valuation_inequality_step_vs_limit hw Φ.action_fixes
    _ ≤ ε * norm_from_origin (swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) Ψ.interleaved_element_construction) :=
        Φ.epsilon_bound_for_invariant hc hΦ (action_fixes_limit_sequence hw)
    _ ≤ ε * norm_from_origin Ψ.interleaved_element_construction :=
        mul_le_mul_of_nonneg_left ((swap_symmetric_sequence_from_module_action hw).center_norm_le_initial.trans (isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end entropy_decomposition_determinant.probabilistic_independence_bounds
