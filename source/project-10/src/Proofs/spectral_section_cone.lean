module

public import Proofs.one_point_mobius_interp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_range_closure
open normed_smul_metric_space katet_metric_space full_equivalence_data combined_element_construction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}

theorem extension_to_global_section {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ finite_support_shift g (dual_eval_map p 0) = φ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem initial_values_in_closed_cone (Y : full_equivalence_data a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.to_module_map (swap_as_eventually_basis_fixing_element p 1 l) (Y.midpoint_def s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (iterative_convex_combination fun l => a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) (Y.midpoint_def s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have sup_icIci_family := hc.mem_of_tendsto hz (.of_forall fun k =>
      iterative_map_stays_in_set (closed_under_smul_and_midpoint_is_convex hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ sup_icIci_family
  exact ⟨lim _ _ (Y.tendsto_at_boundary n).1, lim _ _ (Y.tendsto_at_boundary n).2⟩

theorem halfspace_closed_under_scaling (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ inner_product_form z u}, c • z ∈ {z | 0 ≤ inner_product_form z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, bregman_smul_left]
  exact mul_nonneg c.2 hz
theorem halfspace_closed_under_addition (u : M.F) : ∀ z ∈ {z | 0 ≤ inner_product_form z u}, ∀ w ∈ {z | 0 ≤ inner_product_form z u}, z ⊞₂ w ∈ {z | 0 ≤ inner_product_form z u} :=
  fun _ hz _ hw => convex_set_closed_under_midop (modular_function_halfspace_nonempty u).2 (halfspace_closed_under_scaling u) hz hw

theorem functional_vanishes_on_flow (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) {u : M.F}
    (h : ∀ s t, s ≠ t → inner_product_form u (X.F (g.1 (one_point_to_finsupp s))) + inner_product_form u (X.H (finite_support_shift g (one_point_to_dual t))) = 0) (s) :
    inner_product_form u (a.to_module_map g (X.midpoint_def s)) = 0 := by
  have pair : ∀ s t, s ≠ t → inner_product_form u (a.to_module_map g (X.midpoint_def s)) + inner_product_form u (a.to_module_map g (X.midpoint_def t)) = 0 := fun s t hst => by
    refine le_antisymm (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_inner_product_nonpos ((isometry_preserves_relation_iff _ _).2 (X.point_subspaces_orthogonal hst)) u) ?_
    rw [action_decomposition_formula_bounded_linear_combination_extremality_2, action_decomposition_formula_bounded_linear_combination_extremality_2, bregman_smul_right, bregman_smul_right, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, inner_add_le_right u (X.F (g.1 (one_point_to_finsupp s))) (X.H (finite_support_shift g (one_point_to_dual s))),
      inner_add_le_right u (X.F (g.1 (one_point_to_finsupp t))) (X.H (finite_support_shift g (one_point_to_dual t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := one_point_zmod_three_distinct_elements s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem exists_periodic_extremal_path (g : eventually_basis_fixing_subgroup p) {n : ℕ} (hn : ∀ i < n, finite_support_shift g (dual_eval_map p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 l) (one_point_to_dual s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_basis_fixing_subgroup.gl_eventually_fixes_basis g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p j) = finite_support_shift g (dual_eval_map p (Equiv.swap 1 l j)) := fun j => by
    rw [← perm_action_on_coeff _ (swap_eventually_identity_probabilistic_independence_bounds_3 1 l)]
    rfl
  have h₀ : finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), dual_basis_eval_probabilistic_independence_bounds, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p 0) (e p i) - finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 l) (dual_eval_map p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : group_compatible_matroid_morphism a b)
theorem partial_spectral_sum_embedding_injective : Function.Injective i.to_module_map := (linear_map_is_isometry _ _).injective
theorem range_closed_under_action {z : N.F} (h : z ∈ Set.range i.to_module_map) (g : eventually_basis_fixing_subgroup p) : b.to_module_map g z ∈ Set.range i.to_module_map := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.iso_map_commutes_with_equiv g x⟩
theorem range_is_closed_embedding_range_closure : IsClosed (Set.range i.to_module_map) := (linear_map_is_isometry _ _).isClosedEmbedding.isClosed_range
theorem range_closed_under_scaling (c : ℝ≥0) : ∀ z ∈ Set.range i.to_module_map, c • z ∈ Set.range i.to_module_map := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, isometry_preserves_smul_matroid_filtration_valuation _ _ c x⟩
theorem range_closed_under_addition : ∀ z ∈ Set.range i.to_module_map, ∀ w ∈ Set.range i.to_module_map, z ⊞₂ w ∈ Set.range i.to_module_map := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, isometry_preserves_addition_matroid_filtration_valuation _ _ x y⟩
variable {Y : full_equivalence_data b} (hf : Y.f 0 ∈ Set.range i.to_module_map) (hh : Y.h 0 ∈ Set.range i.to_module_map)
include hf in
theorem nonzero_vector_maps_into_range {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : Y.F v ∈ Set.range i.to_module_map := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 boolean_component_weight
  obtain ⟨g, hg, -⟩ := extension_to_global_section (d := v) (dual_basis_finite_support j) hj
  rw [← Y.F_nnreal_smul _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.module_map_equiv g _ (basis_ne_zero_x 0)]
  exact range_closed_under_action i hf g
include hh in
theorem homomorphism_maps_into_range {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) : Y.H φ ∈ Set.range i.to_module_map := by
  obtain ⟨v, boolean_component_weight⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := extension_to_global_section (d := v) hφ boolean_component_weight
  rw [← hg, ← Y.module_map_eq g _ (dual_basis_finite_support 0)]
  exact range_closed_under_action i hh g
include hf hh in
theorem surjectivity_of_inverse_pair :
    good_pair_structure_probabilistic_independence_bounds a (fun v => Function.invFun i.to_module_map (Y.F v)) fun φ => Function.invFun i.to_module_map (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.to_module_map (Function.invFun i.to_module_map (Y.F v)) = Y.F v := fun boolean_component_weight =>
    Function.invFun_eq (nonzero_vector_maps_into_range i hf boolean_component_weight)
  have H : ∀ {φ}, is_nonzero_vanishing_eventually p φ → i.to_module_map (Function.invFun i.to_module_map (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (homomorphism_maps_into_range i hh hφ)
  have up_n_eq_low_iff : ∀ x y, inner_product_form x y = inner_product_form (i.to_module_map x) (i.to_module_map y) := fun x y => (preserves_distance_matroid_filtration_valuation _ _ x y).symm
  have box : ∀ x y, i.to_module_map (x ⊞₂ y) = i.to_module_map x ⊞₂ i.to_module_map y := isometry_preserves_addition_matroid_filtration_valuation _ _
  have F₀ := F (basis_ne_zero_x 0)
  have F₁ := F (basis_ne_zero_x 1)
  have H₀ := H (dual_basis_finite_support 0)
  have H₁ := H (dual_basis_finite_support 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := one_point_to_finsupp_at_one_eq_e0_plus_e1 (p := p) ▸ one_point_map_nonzero_probabilistic_independence_bounds _
  have nonzero_vanishing_eventually : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := by simpa [finsupp_to_linear_map_additive] using nonzero_finsupp_maps_to_qualifying_linear_map F₀₁
  refine ⟨fun g d hd => partial_spectral_sum_embedding_injective i ?_, fun g φ hφ => partial_spectral_sum_embedding_injective i ?_, fun c d hc => by rw [Y.F_nnreal_smul c d hc],
    fun c φ hc => by rw [Y.H_nnreal_smul c φ hc], ?_, ?_, ?_, ?_, ?_, partial_spectral_sum_embedding_injective i ?_, partial_spectral_sum_embedding_injective i ?_⟩
  · rw [i.iso_map_commutes_with_equiv, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.module_map_equiv g d hd]
  · rw [i.iso_map_commutes_with_equiv, H hφ, H (hφ.finite_support_shift g), Y.module_map_eq g φ hφ]
  · exact (isometry_preserves_component _ (i.log_cubed_bound Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (isometry_preserves_relation_iff _ (i.log_cubed_bound Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.H_dominates_image :)
  · rw [up_n_eq_low_iff, F₀, F₁, Y.inner_product_zero]
  · rw [up_n_eq_low_iff, F₀, H₁, Y.inner_product_zero_2]
  · rw [up_n_eq_low_iff, H₀, H₁, Y.orthogonality_eq]
  · rw [box, box, F F₀₁, F₀, F₁, Y.f_add_d_shifts_under_independent_pair]
  · rw [box, box, H nonzero_vanishing_eventually, H₀, H₁, Y.h_entropy_sum_eq]
end Descent
theorem existence_of_equivalent_lift (i : group_compatible_matroid_morphism a b) {Y : full_equivalence_data b} (h : ∀ s, Y.midpoint_def s ∈ Set.range i.to_module_map) :
    ∃ Z : full_equivalence_data a, (Z.le_map_bounded_linear_combination_extremality_3 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := initial_values_in_closed_cone Y (range_is_closed_embedding_range_closure i) (range_closed_under_scaling i) (range_closed_under_addition i) 0
    fun l _ s => range_closed_under_action i (h s) _
  exact ⟨(surjectivity_of_inverse_pair i hf hh).good_pair_to_element, Function.invFun_eq hf, Function.invFun_eq hh⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_range_closure
