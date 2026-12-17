import Proofs.sieve_symmetry_extension
import Proofs.unit_determinant_dependence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space support_scalar_closure
open entropy_decomposition_determinant.probabilistic_independence_bounds (prod_mk_2 coordinate_projection_probabilistic_independence_bounds)

theorem prop_chain_implication_holds : full_chain_to_iterative_approximation := by
  classical
  intro hM hT hX h_weighted_bound_6 A n S I₀ I y δ e m hI h_last_component_13 h_intro_var_18
  have sub : probabilistic_independence_bounds.measurable_wrt (coordinate_projection_probabilistic_independence_bounds I₀) (coordinate_projection_probabilistic_independence_bounds I) :=
    depends_on_subset ((probabilistic_independence_bounds.independent_family_measure.reindex_depends_on I₀).mono (Finset.coe_subset.2 hI))
  have hK := hM S
  have alg_hom_result : ∀ (P : A.pair_type_of_A_F) (k : exists_renaming_subgroup), A.fiber_map_x P (k • y) = k • A.fiber_map_x P y := fun P k => A.equivariant_under_to P k y
  refine ⟨?_, fun sieve_card_bound h uniform_zero_bound => ?_⟩
  · obtain ⟨sl2_triple_module_conversion, hB1, h1⟩ := h_intro_var_18
    obtain ⟨N₀, hN₀⟩ := bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension.rational_function S.W (fun P J => P ∉ sl2_triple_module_conversion →
        ∃ (Γ : Type) (V : product_finite_type → Γ) (w : (A.residue_map_abbrev P).M.F), DependsOn V (J : Set pair_index_type_entropy_decomposition_determinant) ∧
        Indep V (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
        (∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → loc_rename h V = V → h • w = w) ∧
        (∀ g : exists_renaming_subgroup, is_fixed_by_group_element I₀ g → Indep (loc_rename g V) (prod_mk_2 V (coordinate_projection_probabilistic_independence_bounds I₀)) → dist w (g • w) ≤ δ) ∧
        dist (A.fiber_map_x P y) w ≤ e)
      (fun P J J' left_kernel_of_one_minus_eps hq hP => by
        obtain ⟨Γ, V, w, hE, h_prod_bound⟩ := hq hP
        exact ⟨Γ, V, w, bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension.depends_on_superset_symmetry_extension_2 hE left_kernel_of_one_minus_eps, h_prod_bound⟩)
      (fun P hP => by
        by_cases theta_in_nonunits : P ∈ sl2_triple_module_conversion
        · exact ⟨∅, fun h => absurd theta_in_nonunits h⟩
        · obtain ⟨Γ, V, w, h_ae_linear, h_prod_bound⟩ := h1 P hP theta_in_nonunits
          obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_ae_linear.1
          exact ⟨J, fun _ => ⟨Γ, V, w, left_kernel_of_one_minus_eps, h_ae_linear, h_prod_bound⟩⟩)
    obtain ⟨g, K', hK', h_poly_comb_prop⟩ := probabilistic_independence_bounds.exists_disjoint_renaming ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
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
    obtain ⟨-, -, h_symplectic_invariance⟩ := hT S y (g • y) h_last_component_13 (support_closed_under_scalar_action S h_last_component_13 g)
    have ae_def_exists : S.almost_every_def m fun P => ∃ (Γ : Type) (V : product_finite_type → Γ) (w : (A.residue_map_abbrev P).M.F),
        DependsOn V (N₀ : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep V (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
        (∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → loc_rename h V = V → h • w = w) ∧
        (∀ g : exists_renaming_subgroup, is_fixed_by_group_element I₀ g → Indep (loc_rename g V) (prod_mk_2 V (coordinate_projection_probabilistic_independence_bounds I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.fiber_map_x P y) w ≤ e :=
      ⟨sl2_triple_module_conversion, hB1, fun P hP theta_in_nonunits => hN₀ P hP theta_in_nonunits⟩
    refine hK.mono (hK.and ae_def_exists h_symplectic_invariance) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_nonneg_13, h_ae_linear, hfix, homogeneous_component_preserved_under_move, hdist⟩, -, h2b, -⟩ := hQ
    rw [alg_hom_result Q g] at h2b
    have depends_on_union_2 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
      bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension.depends_on_superset_symmetry_extension_2 h_nonneg_13 (Finset.subset_union_right.trans hsub)
    obtain ⟨scaling_factor_is_one_and_matrix_factorization, free⟩ := hX V I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative depends_on_union_2 h_poly_comb_prop h_ae_linear
    have bilinear_form_g_invariance := scaling_factor_is_one_and_matrix_factorization.mono hI
    have copy : Indep (loc_rename g V) (prod_mk_2 V (coordinate_projection_probabilistic_independence_bounds I)) := free.mono (fun _ _ e => e) fun _ _ e => Prod.ext (depends_on_subset depends_on_union_2 _ _ e)
      (depends_on_subset ((probabilistic_independence_bounds.independent_family_measure.reindex_depends_on I).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    refine ⟨Γ × Γ, prod_mk_2 (loc_rename g V) V, w ⊞₂ g • w, (copy.shift_assoc h_ae_linear).1, fun h uniform_zero_bound hh => ?_, fun g' invariance_proof =>
      (h_weighted_bound_6 (A.residue_map_abbrev Q) V I₀ w δ (h_ae_linear.mono (fun _ _ e => e) sub) hfix homogeneous_component_preserved_under_move).2 g g' bilinear_form_g_invariance invariance_proof (copy.mono (fun _ _ e => e)
        fun _ _ e => Prod.ext (congrArg Prod.fst e :) (sub _ _ (congrArg Prod.snd e))), ?_⟩
    · have hA : loc_rename h (loc_rename g V) = loc_rename g V := congrArg (fun F : product_finite_type → Γ × Γ => fun ω => (F ω).1) hh
      have hB : loc_rename h V = V := congrArg (fun F : product_finite_type → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h uniform_zero_bound hB
      have h_approx_bound_14 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) ((bilinear_form_g_invariance.one_inv_x.mul uniform_zero_bound).mul bilinear_form_g_invariance) (by
          change loc_rename g⁻¹ (loc_rename h (loc_rename g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (A.residue_map_abbrev Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_approx_bound_14]
    · have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.shift_isometry (A.fiber_map_x Q y) (g • A.fiber_map_x Q y) w (g • w)
      have exponential_size_bound := _root_.dist_smul g (A.fiber_map_x Q y) w
      have triangular_map := dist_triangle (A.fiber_map_x Q (y ⊞₂ g • y)) (A.fiber_map_x Q y ⊞₂ g • A.fiber_map_x Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_symplectic_invariance⟩ := hT S y (h • y) h_last_component_13 (support_closed_under_scalar_action S h_last_component_13 h)
    obtain ⟨P, h_meromorphic_entries, ⟨Γ, V, x, h_ae_linear, hfix, homogeneous_component_preserved_under_move, hdist⟩, -, -, h_directed, -⟩ :=
      hK.sieve_bilinear_field (hK.and h_intro_var_18 h_symplectic_invariance) sieve_card_bound
    rw [alg_hom_result P h] at h_directed
    have hx := (h_weighted_bound_6 (A.residue_map_abbrev P) V I₀ x δ (h_ae_linear.mono (fun _ _ e => e) sub) hfix homogeneous_component_preserved_under_move).1 h uniform_zero_bound
    have a1 := dist_triangle4 (A.fiber_map_x P y) x (h • x) (h • A.fiber_map_x P y)
    have exponential_size_bound := _root_.dist_smul h x (A.fiber_map_x P y)
    have product_le_exponential := dist_comm x (A.fiber_map_x P y)
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
