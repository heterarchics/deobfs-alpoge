module

public import Proofs.good_pair_structure
public import Proofs.row_update_invariants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : group_action_on_matroid Γ M) (g : Γ)
theorem action_is_isometry_shifted_map_pairing_identities : Isometry (a.to_module_map g) := linear_map_is_isometry _ _
theorem action_preserves_distance_shifted_map_pairing_identities (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_distance_matroid_filtration_valuation _ _ x y
theorem norm_preserving_map_preserves_norm (x : M.F) : norm_from_origin (a.to_module_map g x) = norm_from_origin x := isometry_preserves_norm_probabilistic_independence_bounds_2 _ _ x
theorem norm_preserving_map_additive (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem matrix_toLin_smul_apply (t : ℝ≥0) (x : M.F) : a.to_module_map g (t • x) = t • a.to_module_map g x := isometry_preserves_smul_matroid_filtration_valuation _ _ t x
theorem norm_preserving_map_preserves_shifted_map_pairing_identities_2 (x : M.F) : (a.to_module_map g x).step_mean = x.step_mean := isometry_preserves_component _ _ x
theorem norm_preserving_map_preserves_shifted_map_pairing_identities_3 {x y z : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x y z) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (a.to_module_map g x) (a.to_module_map g y) (a.to_module_map g z) :=
  (isometry_preserves_ternary_relation_iff _ _).2 h
end Action

theorem exists_g_with_psi_at_zero {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v ∧ finite_support_shift g (dual_eval_map p 0) = ψ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![v] ![ψ] (by simpa using hψ) (by simpa using h)
  exact ⟨g, hg 0⟩
theorem zmodq_module_extension {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ ψ : monic_homogeneous_degree_condition p, is_nonzero_vanishing_eventually p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := linear_independent_implies_dual_functionals ![v] (by simpa using boolean_component_weight)
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem weighted_commutes_with_renaming {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := zmodq_module_extension boolean_component_weight
  exact (exists_g_with_psi_at_zero hψ h).imp fun _ hg => hg.1
theorem geodesic_point_bound {u v : finsupp_zmod_p p} {φ ψ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ) (h₁ : φ u = 1)
    (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ finite_support_shift g (dual_eval_map p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![u, v] ![φ, ψ] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
theorem exists_frame_from_independent_pair {j v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hj : j ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ j = 0) (h : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ finite_support_shift g (dual_eval_map p 1) = ψ := by
  obtain ⟨φ, hφ, h₁⟩ := zmodq_module_extension hj
  have h₂ : (φ - φ v • ψ) j = 1 := by simp [h₁, h0]
  refine geodesic_point_bound (φ := φ - φ v • ψ) ⟨fun h₃ => by simp [h₃] at h₂, ?_⟩ hψ h₂ (by simp [h]) h0 h
  filter_upwards [hφ.2, hψ.2] with n h₄ h₅
  simp [h₄, h₅]
theorem exists_g_for_distinct_one_point_pairs {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s ∧ g.1 (e p 1) = one_point_to_finsupp t := by
  have h₁ : one_point_to_dual t (one_point_to_finsupp s) ≠ 0 := fun h₀ => h (bilinear_form_vanishes_iff_eq_public.1 h₀).symm
  have h₂ : one_point_to_dual s (one_point_to_finsupp t) ≠ 0 := fun h₀ => h (bilinear_form_vanishes_iff_eq_public.1 h₀)
  obtain ⟨g, hg₀, hg₁, -⟩ := geodesic_point_bound (u := one_point_to_finsupp s) (v := one_point_to_finsupp t)
    ((bilinear_form_is_unit t).smul (inv_ne_zero h₁)) ((bilinear_form_is_unit s).smul (inv_ne_zero h₂))
    (by simp [h₁]) (by simp [bilinear_form_vanishes_iff_eq_public]) (by simp [bilinear_form_vanishes_iff_eq_public]) (by simp [h₂])
  exact ⟨g, hg₀, hg₁⟩
theorem embedding_preserves_nonzero_shifted_map_pairing_identities_2 (ι : ℕ ↪ ℕ) {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : lmap_domain_finsupp ι v ≠ 0 :=
  fun h => boolean_component_weight (embed_injective_probabilistic_independence_bounds ι (h.trans (map_zero _).symm))
theorem nonzero_functional_implies_nonzero_vector {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (h : ψ v ≠ 0) : v ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
theorem zero_not_in_range_shifted_map_pairing_identities_2 : 0 ∉ Set.range nat_succ_embedding := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn
@[simp] theorem swap_map_eval_on_embedding (i j n : ℕ) : (swap_as_eventually_basis_fixing_element p i j).1 (e p n) = e p (Equiv.swap i j n) := perm_action_on_basis_probabilistic_independence_bounds _ _ n
@[simp] theorem swap_map_composition_with (i j n : ℕ) : finite_support_shift (swap_as_eventually_basis_fixing_element p i j) (dual_eval_map p n) = dual_eval_map p (Equiv.swap i j n) :=
  perm_action_on_coeff _ _ n

variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (G : full_equivalence_data a)
theorem action_F_on_embedded_vector (g : eventually_basis_fixing_subgroup p) {v} (boolean_component_weight : v ≠ 0) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.F (lmap_domain_finsupp nat_succ_embedding v)) = G.F (lmap_domain_finsupp nat_succ_embedding (g.1 v)) := by
  rw [G.module_map_equiv _ _ (embedding_preserves_nonzero_shifted_map_pairing_identities_2 nat_succ_embedding boolean_component_weight), reindex_hom_intertwines_embed]
theorem action_H_on_embedded_character (g : eventually_basis_fixing_subgroup p) {ψ} (hψ : is_nonzero_vanishing_eventually p ψ) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.H (comap_domain_linear nat_succ_embedding ψ)) = G.H (comap_domain_linear nat_succ_embedding (finite_support_shift g ψ)) := by
  rw [G.module_map_eq _ _ (hψ.comap_domain_linear nat_succ_embedding), ← reindex_hom_commutes_with_action]
theorem action_f_successor_via_F (g : eventually_basis_fixing_subgroup p) (i : ℕ) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.f (i + 1)) = G.F (lmap_domain_finsupp nat_succ_embedding (g.1 (e p i))) := by
  rw [← action_F_on_embedded_vector G g (basis_ne_zero_x i), embed_shift_commutes, nat_succ_embedding_apply]
theorem action_h_successor_via_H (g : eventually_basis_fixing_subgroup p) (i : ℕ) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.h (i + 1)) = G.H (comap_domain_linear nat_succ_embedding (finite_support_shift g (dual_eval_map p i))) := by
  rw [← action_H_on_embedded_character G g (dual_basis_finite_support i), restrict_shift_commutes, nat_succ_embedding_apply]
theorem action_f_zero_is_fixed (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.f 0) = G.f 0 := by
  rw [G.module_map_equiv _ _ (basis_ne_zero_x 0), reindex_hom_fixes_outside_range nat_succ_embedding g zero_not_in_range_shifted_map_pairing_identities_2]
theorem action_h_zero_is_fixed (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.h 0) = G.h 0 :=
  (G.module_map_eq _ _ (dual_basis_finite_support 0)).trans (congrArg G.H (reindex_hom_fixes_shift_outside_range nat_succ_embedding g zero_not_in_range_shifted_map_pairing_identities_2))
theorem f_h_dependent (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (G.f i) (G.h i) := G.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support i) (by simp)
theorem relation_F_H_nonvanishing {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) := G.f_h_orthogonality_nonzero_coeff (hψ.comap_domain_linear nat_succ_embedding) (by rwa [restrict_embed_inverse])
theorem F_invariant_under_scalar {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (h : ψ v ≠ 0) : G.F (lmap_domain_finsupp nat_succ_embedding ((ψ v)⁻¹ • v)) = G.F (lmap_domain_finsupp nat_succ_embedding v) := by
  rw [_root_.map_smul, G.F_nnreal_smul _ _ (inv_ne_zero h)]
theorem orthogonality_f_across_distinct_indices {i j : ℕ} (h : i ≠ j) : G.pairwise_condition_abbreviation i (G.f j) :=
  G.equiv_relation_reflexive.equiv_f_v_orthogonality (dual_basis_finite_support i) (by simp) (basis_ne_zero_x j) (.inl (by simp [h]))
theorem _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.full_equivalence_data.all_four_evals_vanish.orthogonality_X_h_distinct_indices {X : full_equivalence_data a} (hc : X.all_four_evals_vanish G) {i j : ℕ} (h : j ≠ i) :
    G.pairwise_condition_abbreviation i (X.h j) := hc.equiv_h_psi_orthogonality (dual_basis_finite_support i) (by simp) (dual_basis_finite_support j) (.inl (by simp [h]))

theorem constant_eval_implies_zero (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.pairwise_condition_abbreviation (ι i) ξ)
    (ht : ∀ i, inner_product_form ξ (G.h (ι i)) = t) : t = 0 := by
  have h₁ : t ≤ 0 := sublinear_norm_implies_nonpositive (ξ := ξ) (fun n => (G.norm_squared_formula_bounded_linear_combination_extremality ι n).2.le) fun i => by
    rw [dist_symm_normed_cone_structure, ht]
  have h₂ : -t ≤ 0 := sublinear_norm_implies_nonpositive (ξ := ξ) (fun n => (G.norm_squared_formula_bounded_linear_combination_extremality ι n).1.le) fun i => by
    rw [dist_symm_normed_cone_structure, ← ht i, (f_h_dependent G (ι i)).relation_implies_negation (hk i), neg_neg]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
