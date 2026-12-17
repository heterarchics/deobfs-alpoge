module

public import Proofs.mobius_one_point_embedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_range_closure
open normed_smul_metric_space katet_metric_space full_equivalence_data combined_element_construction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem exists_g_with_prescribed_phi {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ twist_by_subgroup_element g (dual_eval_map p 0) = φ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem closed_cone_membership_limit (Y : full_equivalence_data a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.to_module_map (swap_as_eventually_basis_fixing_element p 1 l) (Y.half_sum_def s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := limit_convergence_bounded_linear_combination_extremality Y n
  have m : ∀ s k, average_in_convex_set (fun l => a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) (Y.half_sum_def s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [average_in_convex_set] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have unit_factor_two : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨unit_factor_two _ (hc.mem_of_tendsto t₀ ?_), unit_factor_two _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [avg_eq_smul_midpoint]; exact hs _ _ (m _ _)
theorem nonneg_halfspace_closed_under_scaling (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ fin_sum_inclusion z u}, c • z ∈ {z | 0 ≤ fin_sum_inclusion z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, inner_smul_left_nnreal]; exact mul_nonneg c.coe_nonneg hz
theorem nonneg_halfspace_closed_under_addition (u : M.F) :
    ∀ z ∈ {z | 0 ≤ fin_sum_inclusion z u}, ∀ w ∈ {z | 0 ≤ fin_sum_inclusion z u}, z ⊞₂ w ∈ {z | 0 ≤ fin_sum_inclusion z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [hermitian_trace_form_symmetric u] using additive_pairing u z w)
theorem midpoint_pairing_vanishes (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) {u : M.F}
    (h : ∀ s t, s ≠ t → fin_sum_inclusion u (X.F (g.1 (one_point_to_finsupp s))) + fin_sum_inclusion u (X.H (twist_by_subgroup_element g (one_point_embedding t))) = 0) (s) :
    fin_sum_inclusion u (a.to_module_map g (X.half_sum_def s)) = 0 := by
  have pair : ∀ s t, s ≠ t → fin_sum_inclusion u (a.to_module_map g (X.half_sum_def s)) + fin_sum_inclusion u (a.to_module_map g (X.half_sum_def t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (antipodal_inner_product_nonpos (by rw [← equivariant_map_additive, X.distinct_index_orthogonality hst]; exact map_preserves_zero_matroid_filtration_valuation _ _) u) ?_
    rw [action_decomposition_formula_bounded_linear_combination_extremality_3, action_decomposition_formula_bounded_linear_combination_extremality_3, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
    push_cast
    linarith [h s t hst, h t s hst.symm, additive_pairing u (X.F (g.1 (one_point_to_finsupp s))) (X.H (twist_by_subgroup_element g (one_point_embedding s))),
      additive_pairing u (X.F (g.1 (one_point_to_finsupp t))) (X.H (twist_by_subgroup_element g (one_point_embedding t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := one_point_zmod_three_distinct s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem eventually_disjoint_from_finite_set (g : eventually_basis_fixing_subgroup p) {n : ℕ} (hn : ∀ i < n, twist_by_subgroup_element g (dual_eval_map p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 l) (one_point_embedding s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_basis_fixing_subgroup.g_fixes_basis_eventually g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : twist_by_subgroup_element g (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p 0)) (e p i) = 0 := by
    rw [swap_as_eventually_basis_fixing_element, group_element_maps_dual_basis, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : twist_by_subgroup_element g (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p 1)) (e p i) = 0 := by
    rw [swap_as_eventually_basis_fixing_element, group_element_maps_dual_basis, Equiv.swap_apply_left, hg, basis_eval_at_index_probabilistic_independence_bounds]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change twist_by_subgroup_element g (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 l) (one_point_embedding s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [one_point_embedding, twist_by_subgroup_element, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : equivariant_morphism_structure a b)
theorem partial_spectral_sum_embedding_injective : Function.Injective i.to_module_map := (linear_map_is_isometry _ _).injective
theorem range_preserved_under_action {z : N.F} (h : z ∈ Set.range i.to_module_map) (g : eventually_basis_fixing_subgroup p) :
    b.to_module_map g z ∈ Set.range i.to_module_map := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.to_module_map g x, i.morphism_equivariance g x⟩
theorem range_of_embedding_is_closed : IsClosed (Set.range i.to_module_map) :=
  (linear_map_is_isometry _ _).isClosedEmbedding.isClosed_range
theorem scalar_mul_mem_range (c : ℝ≥0) : ∀ z ∈ Set.range i.to_module_map, c • z ∈ Set.range i.to_module_map := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, map_preserves_smul _ _ c x⟩
theorem add_mem_range : ∀ z ∈ Set.range i.to_module_map, ∀ w ∈ Set.range i.to_module_map, z ⊞₂ w ∈ Set.range i.to_module_map := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, map_preserves_addition_matroid_filtration_valuation _ _ x y⟩
variable {Y : full_equivalence_data b} (hf : Y.f 0 ∈ Set.range i.to_module_map) (hh : Y.h 0 ∈ Set.range i.to_module_map)
include hf in
theorem F_maps_nonzero_into_embedding_range {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : Y.F v ∈ Set.range i.to_module_map := by
  obtain ⟨j, hj : dual_eval_map p j v ≠ 0⟩ := Finsupp.ne_iff.1 boolean_component_weight
  obtain ⟨g, hg, -⟩ := exists_g_with_prescribed_phi (basis_vector_is_finite_support j) hj
  have := range_preserved_under_action i hf g
  rwa [Y.module_map_equiv g _ (basis_ne_zero_x 0), hg, Y.f_map_smul _ _ (inv_ne_zero hj)] at this
include hh in
theorem H_maps_into_embedding_range {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) : Y.H φ ∈ Set.range i.to_module_map := by
  obtain ⟨v, boolean_component_weight⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_g_with_prescribed_phi hφ (d := v) boolean_component_weight
  have := range_preserved_under_action i hh g
  rw [Y.module_map_eq g _ (basis_vector_is_finite_support 0)] at this
  exact hg ▸ this
include hf hh in
theorem F_H_inverse_galois_correspondence :
    good_pair_structure_probabilistic_independence_bounds a (fun v => Function.invFun i.to_module_map (Y.F v)) fun φ => Function.invFun i.to_module_map (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.to_module_map (Function.invFun i.to_module_map (Y.F v)) = Y.F v :=
    fun boolean_component_weight => Function.invFun_eq (F_maps_nonzero_into_embedding_range i hf boolean_component_weight)
  have H' : ∀ {φ}, is_nonzero_vanishing_eventually p φ → i.to_module_map (Function.invFun i.to_module_map (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (H_maps_into_embedding_range i hh hφ)
  have h_preserves_inner : ∀ x y, fin_sum_inclusion (i.to_module_map x) (i.to_module_map y) = fin_sum_inclusion x y := preserves_inner_product _ _
  have cardinality_bound_6 : ∀ x y, i.to_module_map (x ⊞₂ y) = i.to_module_map x ⊞₂ i.to_module_map y := map_preserves_addition_matroid_filtration_valuation _ _
  have mean' : ∀ x, (i.to_module_map x).step_mean = x.step_mean := preserves_valuation _ _
  have F_H_compatibility : ∀ {x y}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (i.to_module_map x) (i.to_module_map y) → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := (map_preserves_relation_matroid_filtration_valuation _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
  have s₂ : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := by
    rw [← finsupp_to_character_of_basis, ← finsupp_to_character_of_basis, ← finsupp_to_character_preserves_addition]; exact nonzero_finsupp_gives_nontrivial_character e₂
  refine
    { module_map_equiv := fun g v boolean_component_weight => partial_spectral_sum_embedding_injective i (by
        rw [i.morphism_equivariance, F' boolean_component_weight, F' (g.1.map_ne_zero_iff.2 boolean_component_weight), Y.module_map_equiv g v boolean_component_weight])
      module_map_eq := fun g φ hφ => partial_spectral_sum_embedding_injective i (by rw [i.morphism_equivariance, H' hφ, H' (hφ.twist_by_subgroup_element g), Y.module_map_eq g φ hφ])
      f_map_smul := fun c v hc => by simp only [Y.f_map_smul c v hc]
      h_map_smul := fun c φ hc => by simp only [Y.h_map_smul c φ hc]
      mean := (mean' _).symm.trans ?_
      weight_inverse_exists := F_H_compatibility ?_
      inner_product_zero := (h_preserves_inner _ _).symm.trans ?_
      inner_product_zero_3 := (h_preserves_inner _ _).symm.trans ?_
      orthogonality_eq := (h_preserves_inner _ _).symm.trans ?_
      f_add_indep_swap := partial_spectral_sum_embedding_injective i ?_
      h_entropy_sum_eq := partial_spectral_sum_embedding_injective i ?_ }
  all_goals simp only [cardinality_bound_6, F' (basis_ne_zero_x 0), F' (basis_ne_zero_x 1), F' e₂, H' (basis_vector_is_finite_support 0),
    H' (basis_vector_is_finite_support 1), H' s₂, Y.mean, Y.weight_inverse_exists, Y.inner_product_zero, Y.inner_product_zero_3, Y.orthogonality_eq, Y.f_add_indep_swap, Y.h_entropy_sum_eq]
end Descent
theorem exists_equiv_preimage (i : equivariant_morphism_structure a b) {Y : full_equivalence_data b} (h : ∀ s, Y.half_sum_def s ∈ Set.range i.to_module_map) :
    ∃ Z : full_equivalence_data a, (Z.map_isometry_bounded_linear_combination_extremality_2 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := closed_cone_membership_limit Y (range_of_embedding_is_closed i) (scalar_mul_mem_range i) (add_mem_range i) 0
    fun _ _ s => range_preserved_under_action i (h s) _
  exact ⟨(F_H_inverse_galois_correspondence i hf hh).dense_embedding_construction_dense_module_evaluation_3, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_range_closure
