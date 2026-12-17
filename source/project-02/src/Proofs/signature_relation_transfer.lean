module

public import Proofs.cross_orthogonality_relations
public import Proofs.probabilistic_independence_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
open normed_smul_metric_space katet_metric_space full_equivalence_data shifted_map_pairing_identities

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {Y G W Y₁ Y₂ : full_equivalence_data a} {Φ : approximation_structure_probabilistic_independence_bounds Y 0}

theorem sig_preservation_under_eq {ε : ℝ} (h : Y₁ = Y₂) (Φ : approximation_structure_probabilistic_independence_bounds Y₁ ε) : ∃ Ψ : approximation_structure_probabilistic_independence_bounds Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.interleaved_element_construction = Φ.interleaved_element_construction := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem relation_transfer_via_sections {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hn : Y.pairwise_condition_abbreviation 0 n) (hn' : Y.pairwise_condition_abbreviation 0 n')
    (hs : ∀ s, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' (Y.F (one_point_to_finsupp s))) (h₁ : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 n) (h₂ : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 n') : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' Φ.H₀ := by
  have sum : ∑ s, inner_product_form (Y.F (one_point_to_finsupp s)) n + ∑ s, inner_product_form (Y.F (one_point_to_finsupp s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.index_map_fin3_to_fin7 (hs s)
  exact h.zeta_map_compl_le_sup (by linarith [h₁ hn, h₂ hn'])
theorem level_2_relation_from (hc : all_four_evals_vanish G Y) (h₁ : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 (G.f 2)) (h₂ : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 (G.h 2)) : G.pairwise_condition_abbreviation 2 Φ.H₀ :=
  relation_transfer_via_sections (f_h_dependent G 2) (relation_preserves_f hc 0 2) (relation_preserves_h hc 0 2)
    (fun s => hc.symm.equiv_f_v_orthogonality (dual_basis_finite_support 2) (by simp) (one_point_map_nonzero_probabilistic_independence_bounds s) (.inl (by
      induction s using OnePoint.rec <;> simp [one_point_to_finsupp]))) h₁ h₂
theorem relation_at_H0_from (hc : all_four_evals_vanish G Y) (h₁ : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 G.V) (h₂ : Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 G.V') : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element G.V G.V' Φ.H₀ :=
  relation_transfer_via_sections G.v_and_v_prime_orthogonal ((f_h_dependent Y 0).mirror_add (relation_preserves_f hc 0 0) (relation_preserves_f hc 0 1))
    ((f_h_dependent Y 0).mirror_add (relation_preserves_h hc 0 0) (relation_preserves_h hc 0 1)) (fun s => (hc.symm.equiv_preserves_betweenness_with_vertices s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem level_1_from_level_0_and_relation {z : M.F} (h₀ : G.pairwise_condition_abbreviation 0 z) (hV : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element G.V G.V' z) : G.pairwise_condition_abbreviation 1 z := by
  have o := f_h_dependent G 0
  have h₁ := o.inner_add_le_right (relation_preserves_f G.equiv_relation_reflexive 0 1) h₀
  have h₂ := o.symm.inner_add_le_right (relation_preserves_h G.equiv_relation_reflexive 0 1).symm h₀.symm
  have h₃ : inner_product_form z G.V + inner_product_form z G.V' = 0 := G.v_and_v_prime_orthogonal.index_map_fin3_to_fin7 hV
  rw [V, V', add2_comm, add2_comm (G.h 0), h₁, h₂] at h₃
  exact (f_h_dependent G 1).zeta_map_compl_le_sup (by linarith [o.relation_implies_negation h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem nonpositive_at {i : ℕ} {z : M.F} (h : G.pairwise_condition_abbreviation i z) : negative_inner_sum (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((f_h_dependent G i).index_map_fin3_to_fin7 h)).le

theorem sum_of_squares_bound_orthogonal_family_cross_orthogonality [IsAlgClosed K] (hM : M.top_val = 1) (h₁ : good_tuple_structure_growth_sequence_moments Y W Y₁) (h₂ : good_tuple_structure_growth_sequence_moments W Y₂ Y)
    (v₁ : Φ.tree_node_tree_pullback_submodule 0 Y₁) (v₂ : Φ.tree_node_tree_pullback_submodule 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * negative_inner_sum (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * norm_from_origin (W.f 0)) ^ 2 := by
  have o := f_h_dependent Y 0
  have power_of_two_bound_approximation_framework := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.relation_sum_backward.1, add2_comm (Y.f 0), o.add_right_inv (relation_preserves_h power_of_two_bound_approximation_framework 0 0)]
  have w₁ := v₁ (relation_preserves_f (h₁.Le_implies_mem Y.equiv_relation_reflexive power_of_two_bound_approximation_framework) 0 0)
  have w₂ := v₂ (relation_preserves_f (h₂.triangle_mem_left_third power_of_two_bound_approximation_framework Y.equiv_relation_reflexive) 0 0)
  have n₁ : norm_from_origin (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ norm_add_sq_x (Y.f 0) (W.f 0)
  have n₂ : norm_from_origin (Y₂.f 0) ^ 2 = _ := h₂.relation_sum_backward.1 ▸ norm_add_sq_x (Y.f 0) (W.h 0)
  rw [(f_h_dependent W 0).relation_implies_negation (relation_preserves_f h₁.1 0 0), (f_h_dependent W 0).F_variance_equals_norm] at n₂
  rw [← h₁.relation_sum_backward.1, S_squared_formula hM, S_squared_formula hM, n₁] at w₁
  rw [e₂, S_squared_formula hM, S_squared_formula hM, n₂, (f_h_dependent W 0).F_variance_equals_norm] at w₂
  rw [negative_inner_sum]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * norm_from_origin (W.f 0))]

theorem tendsto_ratio_implies_nonpositive {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
