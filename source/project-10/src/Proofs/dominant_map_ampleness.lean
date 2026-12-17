module

public import Proofs.probabilistic_independence_bounds
public import Proofs.approximation_extension_compatibility
import Proofs.galois_step_family_lift
import Proofs.matrix_submodule_rank

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem exists_dominant_map_compatible_family (O : equivariant_module K (eventually_basis_fixing_subgroup p)) {ι : Type} (𝒢 : ι → full_equivalence_data O.a)
    (h : ∀ i k, all_four_evals_vanish (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_valuation_subring_2 : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O₁.a) (j : group_compatible_matroid_morphism h_valuation_subring_2.a O₁.a) (h_full_equiv : ι → full_equivalence_data h_valuation_subring_2.a),
      complementary_pair h_valuation_subring_2.a ∧ ∀ i, d.perm_preserves_agreement_sets (𝒢 i) ((h_full_equiv i).le_map_bounded_linear_combination_extremality_3 j) := by
  obtain ⟨O₁, d, step_bound_transfer, min⟩ := exists_optimal_distance_preserver O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).H_dominates_image
  let map_step_bound : ι → full_equivalence_data O₁.a := fun i => (𝒢 i).map d (step_bound_transfer i)
  have h₁ : ∀ i k, all_four_evals_vanish (map_step_bound i) (map_step_bound k) := fun i k =>
    ((map_is_related_to_image_under_distance_map d (step_bound_transfer i)).Le_implies_mem (map_is_related_to_image_under_distance_map d (step_bound_transfer k)) (h i k)).1
  obtain ⟨h_valuation_subring_2, j, h_full_equiv, eqv, cl, gen⟩ := step_family_covering_existence O₁ map_step_bound
  refine ⟨O₁, h_valuation_subring_2, d, j, h_full_equiv, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.to_module_map g (j.to_module_map u) = j.to_module_map u := fun g => by rw [← j.iso_map_commutes_with_equiv, hu]
  obtain ⟨O₂, c, V', full_step_window_sub, -⟩ := invariant_vector_transfer O₁ (j.to_module_map u) fix
  have over_rationals_type := min O₂ c fun i => (map_preserves_parallel_and_between full_step_window_sub (step_bound_transfer i) fun t =>
    fixed_step_convergence (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (step_function_structure_entropy_decomposition_determinant.step · t) (fix g)).1
  let 𝒰 : Set (h_valuation_subring_2.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.full_step_window_sub Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.map_top_is_top Unit).trans j.hom.hom_map_top_hom_submodule_lattice_action_2.symm⟩
  have bounded_annihilator_existence : ∀ κ [Fintype κ], h_valuation_subring_2.M.approximable_set_matroid_filtration_valuation 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (finite_strict_complete_distance.val_mono_of_divides ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := exists_hom_extending_rank_preserver (j.map_gen_x.trans c).tosubmodule_morphism top bounded_annihilator_existence fun m n t A hA => by
    choose B hB using hA
    have e := congrFun over_rationals_type ⟨m, n, t, B⟩
    simp only [rank_of_matrix_submodule_data, equivariant_matroid_morphism.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.log_cubed_bound, finite_strict_complete_distance.app_preserves_supremum_matroid_filtration_valuation_2]
    simp only [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_commutes_with_smul_span]
    exact e
  have log_cubed_bound : ∀ κ [Fintype κ] (A : h_valuation_subring_2.M.Sub κ), finite_strict_complete_distance.log_cubed_bound (M := O₂.M) (φ.app κ A) = finite_strict_complete_distance.log_cubed_bound A :=
    fun κ _ A => by rw [hφ, finite_strict_complete_distance.submodule_morphism.length_preserved_by_graded]
  have to_module_map : ∀ x, finite_strict_complete_distance.cone_maps_to_cone φ (log_cubed_bound Unit) x = c.to_module_map (j.to_module_map x) := fun x => step_function_structure_entropy_decomposition_determinant.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, log_cubed_bound, V', to_module_map u ▸ full_step_window_sub.H_dominates_image, fun x => to_module_map u ▸ to_module_map x ▸ full_step_window_sub.step_bound_transfer _⟩
set_option linter.unusedVariables false in
theorem approximation_structure_probabilistic_independence_bounds.ampleness_epsilon_bound (hM : M.top_val = 1) (hc : complementary_pair a) {X : full_equivalence_data a} {ε ε' : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε) (hΦ : Φ.filter_structure_shift_lift_convexity ε)
    (Ψ : approximation_structure_probabilistic_independence_bounds X.global_map ε') : inner_product_form Φ.interleaved_element_construction (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.interleaved_element_construction) ≤ ε * norm_from_origin Ψ.interleaved_element_construction := by
  have hw := Ψ.psi_component_invariant
  refine (valuation_bound_one_step hw Φ.group_action_fixes).trans ((Φ.valuation_of_phi_bounded hc hΦ (limit_fixed_by_group_action hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((orbit_sequence_is_cauchy hw).norm_limit_le_norm_first_term.trans_eq (isometry_preserves_norm_probabilistic_independence_bounds_2 _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end entropy_decomposition_determinant.probabilistic_independence_bounds
