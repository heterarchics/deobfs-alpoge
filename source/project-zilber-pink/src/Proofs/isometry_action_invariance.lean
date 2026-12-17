module

public import Proofs.bounded_linear_equivalence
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
theorem action_preserves_distance_shifted_map_pairing_identities (x y : M.F) : fin_sum_inclusion (a.to_module_map g x) (a.to_module_map g y) = fin_sum_inclusion x y := preserves_inner_product _ _ x y
theorem norm_preserving_map_preserves_norm (x : M.F) : p_adic_norm_formula (a.to_module_map g x) = p_adic_norm_formula x := isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ x
theorem complex_shift_existence (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem matrix_vec_mul_smul (t : ℝ≥0) (x : M.F) : a.to_module_map g (t • x) = t • a.to_module_map g x := map_preserves_smul _ _ t x
theorem norm_preserving_map_preserves_shifted_map_pairing_identities_2 (x : M.F) : (a.to_module_map g x).step_mean = x.step_mean := preserves_valuation _ _ x
theorem relation_invariant_under_action {x y z : M.F} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x y z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (a.to_module_map g x) (a.to_module_map g y) (a.to_module_map g z) := (preserves_relation_matroid_filtration_valuation_3 _ _).2 h

end Action

theorem exists_g_from_vanishing_character {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v ∧ twist_by_subgroup_element g (dual_eval_map p 0) = ψ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
theorem nonzero_element_has_nonvanishing_functional {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ ψ : complex_structure_matrix p, is_nonzero_vanishing_eventually p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := dual_basis_exists_for_independent ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem exists_gamma_property {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := nonzero_element_has_nonvanishing_functional boolean_component_weight
  exact (exists_g_from_vanishing_character hψ h).imp fun _ => And.left
theorem pair_sum_bound {u v : finsupp_zmod_p p} {φ ψ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ twist_by_subgroup_element g (dual_eval_map p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
theorem exists_g_nonzero_j_character {j v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hj : j ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ twist_by_subgroup_element g (dual_eval_map p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := dual_basis_exists_for_independent ![j, v] hind
  exact pair_sum_bound (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
theorem exists_g_two_distinct_points {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s ∧ g.1 (e p 1) = one_point_to_finsupp t := by
  have z : ∀ r, one_point_embedding r (one_point_to_finsupp (p := p) r) = 0 := fun r => bilinear_form_vanishes_iff_eq_public.2 rfl
  have hs : one_point_embedding t (one_point_to_finsupp (p := p) s) ≠ 0 := fun h' => h (bilinear_form_vanishes_iff_eq_public.1 h').symm
  have ht : one_point_embedding s (one_point_to_finsupp (p := p) t) ≠ 0 := fun h' => h (bilinear_form_vanishes_iff_eq_public.1 h')
  exact (pair_sum_bound (u := one_point_to_finsupp s) (v := one_point_to_finsupp t)
    ((one_point_pairing_finite_support t).smul (inv_ne_zero hs)) ((one_point_pairing_finite_support s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h => ⟨h.1, h.2.1⟩
theorem embedding_nonzero_scaled_gamma_and_measure_construction (ι : ℕ ↪ ℕ) {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : lmap_domain_finsupp ι v ≠ 0 :=
  (map_ne_zero_iff _ (shift_embedding_injective ι)).2 boolean_component_weight
theorem nonvanishing_eval_implies_nonzero {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (h : ψ v ≠ 0) : v ≠ 0 :=
  ne_of_apply_ne ψ (by rwa [map_zero])
theorem zero_not_in_range_shifted_map_pairing_identities_3 : 0 ∉ Set.range nat_succ_embedding := fun ⟨n, hn⟩ => by simp at hn
@[simp] theorem swap_action_on_basis (i j n : ℕ) : (swap_as_eventually_basis_fixing_element p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  group_element_maps_basis _ _ n
@[simp] theorem swap_action_on_dual_basis (i j n : ℕ) :
    twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p i j) (dual_eval_map p n) = dual_eval_map p (Equiv.swap i j n) := group_element_maps_dual_basis _ _ n

variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (G : full_equivalence_data a)
theorem equivariance_on_F (g : eventually_basis_fixing_subgroup p) {v} (boolean_component_weight : v ≠ 0) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.F (lmap_domain_finsupp nat_succ_embedding v)) = G.F (lmap_domain_finsupp nat_succ_embedding (g.1 v)) := by
  rw [G.module_map_equiv _ _ (embedding_nonzero_scaled_gamma_and_measure_construction nat_succ_embedding boolean_component_weight), reindex_hom_intertwines_embed]
theorem equivariance_on_H (g : eventually_basis_fixing_subgroup p) {ψ} (hψ : is_nonzero_vanishing_eventually p ψ) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.H (comap_domain_linear nat_succ_embedding ψ)) = G.H (comap_domain_linear nat_succ_embedding (twist_by_subgroup_element g ψ)) :=
  (G.module_map_eq _ _ (hψ.comap_domain_linear nat_succ_embedding)).trans (congrArg G.H (restriction_action_commute nat_succ_embedding g ψ))
theorem equivariance_on_f_shifted (g : eventually_basis_fixing_subgroup p) (i : ℕ) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.f (i + 1)) = G.F (lmap_domain_finsupp nat_succ_embedding (g.1 (e p i))) := by
  simpa only [embed_shift_commutes, nat_succ_embedding_apply] using equivariance_on_F G g (basis_ne_zero_x (p := p) i)
theorem equivariance_on_h_shifted (g : eventually_basis_fixing_subgroup p) (i : ℕ) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.h (i + 1)) = G.H (comap_domain_linear nat_succ_embedding (twist_by_subgroup_element g (dual_eval_map p i))) := by
  simpa only [shift_embedding_commute, nat_succ_embedding_apply] using equivariance_on_H G g (basis_vector_is_finite_support (p := p) i)
theorem equivariance_on_f_zero (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.f 0) = G.f 0 :=
  (G.module_map_equiv _ _ (basis_ne_zero_x 0)).trans (congrArg G.F (restriction_fixes_outside nat_succ_embedding g zero_not_in_range_shifted_map_pairing_identities_3))
theorem action_h_zero_is_fixed (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (G.h 0) = G.h 0 :=
  (G.module_map_eq _ _ (basis_vector_is_finite_support 0)).trans (congrArg G.H (restriction_fixes_outside_vector nat_succ_embedding g zero_not_in_range_shifted_map_pairing_identities_3))
theorem dual_pair_predicate_holds (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (G.f i) (G.h i) := G.F_H_compatibility (basis_vector_is_finite_support i) (by simp)
theorem relation_F_H_nonvanishing {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) := G.F_H_compatibility (hψ.comap_domain_linear nat_succ_embedding) (by rwa [restrict_embed_inverse])
theorem F_invariant_under_scaling {v : finsupp_zmod_p p} {ψ : complex_structure_matrix p} (h : ψ v ≠ 0) :
    G.F (lmap_domain_finsupp nat_succ_embedding ((ψ v)⁻¹ • v)) = G.F (lmap_domain_finsupp nat_succ_embedding v) := by
  rw [map_smul, G.f_map_smul _ _ (inv_ne_zero h)]
theorem orthogonality_f_across_distinct_indices {i j : ℕ} (h : i ≠ j) : G.pairwise_condition_abbreviation i (G.f j) :=
  G.reflexive_bounded_linear_combination_extremality.equiv_relation_F_H_pairing (basis_vector_is_finite_support i) (by simp) (basis_ne_zero_x j) (.inl (by simp [h]))
theorem _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.full_equivalence_data.all_four_evals_vanish.support_disjointness {X : full_equivalence_data a} (hc : X.all_four_evals_vanish G)
    {i j : ℕ} (h : j ≠ i) : G.pairwise_condition_abbreviation i (X.h j) :=
  hc.equiv_relation_H_H_pairing (basis_vector_is_finite_support i) (by simp) (basis_vector_is_finite_support j) (.inl (by simp [h]))
theorem constant_value_is_zero (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.pairwise_condition_abbreviation (ι i) ξ)
    (ht : ∀ i, fin_sum_inclusion ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := nonpositive_limit_under_growth_bound (fun n => (G.norm_squared_embedding_identity ι n).2.le) fun i => by
    rw [hermitian_trace_form_symmetric, ht]
  have down : -t ≤ 0 := nonpositive_limit_under_growth_bound (fun n => (G.norm_squared_embedding_identity ι n).1.le) fun i => by
    linarith [(dual_pair_predicate_holds G (ι i)).pairing_antisymmetry_row_update_invariants (hk i), ht i, hermitian_trace_form_symmetric ξ (G.f (ι i))]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
