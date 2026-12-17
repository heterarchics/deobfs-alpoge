import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.independence_transfer_isometry
import Proofs.symmetry_extension_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace support_scalar_closure

theorem support_closed_under_scalar_action {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {y : A.M.F} (hy : S.main_arithmetic_geometry_results y) (g : exists_renaming_subgroup) :
    S.main_arithmetic_geometry_results (g • y) :=
  ⟨hy.1.map_submodule_by_linear g, asymptotic_bounds_and_scaling.group_action_preserves_bounded hy.2.1 g, (A.degree_invariant_under_torsor g hy.1).trans_le hy.2.2⟩

end support_scalar_closure

open support_scalar_closure in
theorem sieve_to_symmetry_extension_implication : implication_chain_to_sieve_bilinear_intersection_axioms_2 := by
  classical
  intro hM hT h_weighted_bound_5 A n S I y δ e m h_last_component_11 h_intro_var_17
  have hK := hM S
  have alg_hom_result : ∀ (P : A.e7_structure) (k : exists_renaming_subgroup), A.field_map P (k • y) = k • A.field_map P y := fun P k => A.restriction_commutes_with_map P k y
  refine ⟨?_, fun sieve_card_bound h => ?_⟩
  · obtain ⟨germ_valuation_axioms, hB1, h1⟩ := h_intro_var_17
    obtain ⟨N₀, hN₀⟩ := bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.symmetry_extension.diophantine_union S.W (fun P J => P ∉ germ_valuation_axioms →
        ∃ (Γ : Type) (V : saturation_set → Γ) (w : (A.lift_zmod_equidistribution_approximation P).M.F), DependsOn V (J : Set pair_index_type_entropy_decomposition_determinant) ∧
        Indep V (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
        (∀ h : exists_renaming_subgroup, loc_action h V = V → h • w = w) ∧ (∀ g : exists_renaming_subgroup, Indep (loc_action g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.field_map P y) w ≤ e)
      (fun P J J' left_kernel_of_one_minus_eps hq hP => by
        obtain ⟨Γ, V, w, hE, h_prod_bound⟩ := hq hP
        exact ⟨Γ, V, w, bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.symmetry_extension.depends_on_superset_symmetry_extension_2 hE left_kernel_of_one_minus_eps, h_prod_bound⟩)
      (fun P hP => by
        by_cases theta_in_nonunits : P ∈ germ_valuation_axioms
        · exact ⟨∅, fun h => absurd theta_in_nonunits h⟩
        · obtain ⟨Γ, V, w, h_ae_linear, h_prod_bound⟩ := h1 P hP theta_in_nonunits
          obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_ae_linear.1
          exact ⟨J, fun _ => ⟨Γ, V, w, left_kernel_of_one_minus_eps, h_ae_linear, h_prod_bound⟩⟩)
    obtain ⟨g, K', hK', h_poly_comb_prop⟩ := probabilistic_independence_bounds.exists_disjoint_extension ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have moller_column_decomposition : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have modular_difference_expression_derivative : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have eval_linear_fiber_at_infinity : bounded_height_framework.E.ultraproduct_transfer_framework.renaming_disjoint_prop I g := ⟨(I ∪ N₀) \ I ∪ K', moller_column_decomposition, (probabilistic_independence_bounds.related_by_perm_on_finset.renaming h_poly_comb_prop).1⟩
    refine ⟨g, eval_linear_fiber_at_infinity, ?_⟩
    obtain ⟨-, -, h_symplectic_invariance⟩ := hT S y (g • y) h_last_component_11 (support_closed_under_scalar_action S h_last_component_11 g)
    have ae_def_exists : S.weight_exception_sum_bound m fun P => ∃ (Γ : Type) (V : saturation_set → Γ) (w : (A.lift_zmod_equidistribution_approximation P).M.F),
        DependsOn V (N₀ : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep V (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
        (∀ h : exists_renaming_subgroup, loc_action h V = V → h • w = w) ∧
        (∀ g : exists_renaming_subgroup, Indep (loc_action g V) V → dist w (g • w) ≤ δ) ∧ dist (A.field_map P y) w ≤ e :=
      ⟨germ_valuation_axioms, hB1, fun P hP theta_in_nonunits => hN₀ P hP theta_in_nonunits⟩
    refine hK.mono (hK.and ae_def_exists h_symplectic_invariance) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_nonneg_17, h_ae_linear, hfix, homogeneous_component_preserved_under_move, hdist⟩, -, h2b, -⟩ := hQ
    rw [alg_hom_result Q g] at h2b
    have depends_on_union : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
      bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.symmetry_extension.depends_on_superset_symmetry_extension_2 h_nonneg_17 (Finset.subset_union_right.trans hsub)
    have indep_transfer_2 := bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.Indep.independence_transfer_main V I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative depends_on_union h_poly_comb_prop h_ae_linear
    refine ⟨Γ × Γ, probabilistic_independence_bounds.pair_height_add (loc_action g V) V, w ⊞₂ g • w, indep_transfer_2.2, fun h hh => ?_,
      fun g' => (h_weighted_bound_5 (A.lift_zmod_equidistribution_approximation Q) V w δ h_ae_linear.1 hfix homogeneous_component_preserved_under_move).2 g g' indep_transfer_2.1, ?_⟩
    · have hA : loc_action h (loc_action g V) = loc_action g V := congrArg (fun F : saturation_set → Γ × Γ => fun ω => (F ω).1) hh
      have hB : loc_action h V = V := congrArg (fun F : saturation_set → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_approx_bound_19 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change loc_action g⁻¹ (loc_action h (loc_action g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (A.lift_zmod_equidistribution_approximation Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_approx_bound_19]
    · have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (A.field_map Q y) (g • A.field_map Q y) w (g • w)
      have bound_iterated := _root_.dist_smul g (A.field_map Q y) w
      have three_way_shifted_sum := dist_triangle (A.field_map Q (y ⊞₂ g • y)) (A.field_map Q y ⊞₂ g • A.field_map Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_symplectic_invariance⟩ := hT S y (h • y) h_last_component_11 (support_closed_under_scalar_action S h_last_component_11 h)
    obtain ⟨P, h_meromorphic_entries, ⟨Γ, V, x, h_ae_linear, hfix, homogeneous_component_preserved_under_move, hdist⟩, -, -, h_directed, -⟩ :=
      hK.sieve_bilinear_field (hK.and h_intro_var_17 h_symplectic_invariance) sieve_card_bound
    rw [alg_hom_result P h] at h_directed
    have hx := (h_weighted_bound_5 (A.lift_zmod_equidistribution_approximation P) V x δ h_ae_linear.1 hfix homogeneous_component_preserved_under_move).1 h
    have a1 := dist_triangle4 (A.field_map P y) x (h • x) (h • A.field_map P y)
    have bound_iterated := _root_.dist_smul h x (A.field_map P y)
    have k_leq_R_bound := dist_comm x (A.field_map P y)
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
