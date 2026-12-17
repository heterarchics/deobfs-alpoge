module

public import Proofs.orthogonal_invariant_preservation

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
open normed_smul_metric_space katet_metric_space
variable {Γ Δ Θ : Type}

theorem measurable_self (Z : product_finite_type → Γ) : measurable_wrt Z Z := fun _ _ e => e
theorem relation_left_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem relation_right_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem relation_composition_right (f : Γ → Δ) (Z : product_finite_type → Γ) : measurable_wrt (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem indep_pair_left_component {Z : product_finite_type → Γ} {Y : product_finite_type → Δ} {Y' : product_finite_type → Θ} (h : Indep Z (computable_pair_computable_function_closure_5_2 Y Y')) : Indep Z Y :=
  h.mono (measurable_self Z) (relation_left_projection Y Y')
theorem indep_pair_right_component {Z : product_finite_type → Γ} {Y : product_finite_type → Δ} {Y' : product_finite_type → Θ} (h : Indep Z (computable_pair_computable_function_closure_5_2 Y Y')) : Indep Z Y' :=
  h.mono (measurable_self Z) (relation_right_projection Y Y')

theorem pairwise_disjoint_renamings {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
    Disjoint I I' ∧ DependsOn (loc_rename g Z) (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn (loc_rename g Z') (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨B, hB, hB'⟩ := h.indep_exists_block
  have back : ∀ {Θ : Type} {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {V : product_finite_type → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (loc_rename B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← tree_node_tree_pullback_submodule.move_le_iff_le B.g.1, rename_ker_eq_move, ← tree_node_tree_pullback_submodule.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.loc_rename B.g⁻¹).implies_exists
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, depends_on_iff_ker_containment.2 (back hB),
    depends_on_iff_ker_containment.2 ((complement_of_set_difference A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem depends_on_transfer_renaming_fixed_point_projection {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z I) (h' : measurable_wrt Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem preserved_under_map_renaming_stabilizer_and_projections {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : measurable_wrt Z' Z) (g : equiv_relabeling_as_monodromy_matrix) : measurable_wrt (loc_rename g Z') (loc_rename g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem exists_equiv_of_measurable {E E' : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' ∧ loc_rename g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.computable_pair_computable_function_closure_5_2 h.2.1) (h_k_exists_2.1.computable_pair_computable_function_closure_5_2 h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, h_k_exists_2.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem equiv_map_constant_on {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {E E' : product_finite_type → Γ}
    (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') : norm_from_origin (x E) = norm_from_origin (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 h_k_exists_2.1 fun c => by rw [hE.2, h_k_exists_2.2]
  rw [← hx g E hE, norm_from_origin, norm_from_origin, ← dist_smul g, smul_zero_eq_zero_indexed_family_kernel_2]

variable [AddCommGroup Γ]
theorem shift {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z) (κ : Δ → Γ) :
    uniform_random_variable (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.eval_succ_poly hE fun z => Equiv.addRight (κ z)

structure independent_pair_structure (A D : product_finite_type → Γ) (Z : product_finite_type → Δ) : Prop where
  proper_action_data : uniform_random_variable A
  proper_action_data_2 : uniform_random_variable D
  indA : Indep A (computable_pair_computable_function_closure_5_2 D Z)
  derivation_poly_independence_multi : Indep D Z

theorem existence_polynomial_nonvanishing {A : product_finite_type → Γ} {Z : product_finite_type → Δ} (hA : uniform_random_variable A) (h : Indep A Z) : ∃ D, independent_pair_structure A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_independent_surjective Γ (hA.1.computable_pair_computable_function_closure_5_2 h.2.1)
  exact ⟨D, hA, hD, (ind.shift_assoc h).2, indep_pair_right_component ind⟩

namespace independent_pair_structure
variable {A D : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : independent_pair_structure A D Z)
include h
omit [AddCommGroup Γ] in
theorem indep_pair_D_vs_AD_Z : Indep D (computable_pair_computable_function_closure_5_2 A Z) := (h.indA.shift_assoc h.derivation_poly_independence_multi).2
omit [AddCommGroup Γ] in
theorem indep_pair_A_vs_Z : Indep A Z := indep_pair_right_component h.indA
omit [AddCommGroup Γ] in
theorem pair_AD_satisfies : uniform_random_variable (computable_pair_computable_function_closure_5_2 A D) := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h.proper_action_data, h.proper_action_data_2, indep_pair_left_component h.indA⟩
theorem left (κ : Γ × Δ → Γ) : independent_pair_structure (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.proper_action_data h.indA κ).1, h.proper_action_data_2, (shift h.proper_action_data h.indA κ).2, h.derivation_poly_independence_multi⟩
theorem right (κ : Δ → Γ) : independent_pair_structure A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.proper_action_data, (shift h.proper_action_data_2 h.derivation_poly_independence_multi κ).1,
    h.indA.mono (measurable_self A) (relation_composition_right (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (computable_pair_computable_function_closure_5_2 D Z)),
    (shift h.proper_action_data_2 h.derivation_poly_independence_multi κ).2⟩
end independent_pair_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
