module

public import Proofs.dual_pair_orthogonality
public import Proofs.quadratic_embedding_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
open normed_smul_metric_space katet_metric_space full_equivalence_data shifted_map_pairing_identities

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {Y G W Y₁ Y₂ : full_equivalence_data a} {Φ : approximation_structure_probabilistic_independence_bounds Y 0}
theorem transport_eq {ε : ℝ} (h : Y₁ = Y₂) (Φ : approximation_structure_probabilistic_independence_bounds Y₁ ε) :
    ∃ Ψ : approximation_structure_probabilistic_independence_bounds Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing = Φ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem relation_transfer_orthogonal_family_cross_orthogonality {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hn : Y.pairwise_condition_abbreviation 0 n) (hn' : Y.pairwise_condition_abbreviation 0 n')
    (hs : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (Y.F (one_point_to_finsupp s))) (h₁ : Φ.transcendence_setup_transcendence_approximation_main 0 n) (h₂ : Φ.transcendence_setup_transcendence_approximation_main 0 n') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ => (h.bilinear_form_tau_equivalence _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.zeta_triple_ordering_one (by linarith [h₁ hn, h₂ hn'])
theorem graph_property_at_two (hc : all_four_evals_vanish G Y) (h₁ : Φ.transcendence_setup_transcendence_approximation_main 0 (G.f 2)) (h₂ : Φ.transcendence_setup_transcendence_approximation_main 0 (G.h 2)) :
    G.pairwise_condition_abbreviation 2 Φ.H₀ :=
  relation_transfer_orthogonal_family_cross_orthogonality (dual_pair_predicate_holds G 2) (dual_pair_Y_f hc 0 2) (dual_pair_Y_h hc 0 2)
    (fun s => hc.symm.equiv_relation_F_H_pairing (basis_vector_is_finite_support 2) (by simp) (one_point_embedding_nonzero s)
      (.inl (by cases s <;> simp [one_point_to_finsupp]))) h₁ h₂
theorem relation_at_vertices (hc : all_four_evals_vanish G Y) (h₁ : Φ.transcendence_setup_transcendence_approximation_main 0 G.V) (h₂ : Φ.transcendence_setup_transcendence_approximation_main 0 G.V') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate G.V G.V' Φ.H₀ :=
  relation_transfer_orthogonal_family_cross_orthogonality G.V_V_prime_orthogonal ((dual_pair_predicate_holds Y 0).between_add_closed (dual_pair_Y_f hc 0 0) (dual_pair_Y_f hc 0 1))
    ((dual_pair_predicate_holds Y 0).between_add_closed (dual_pair_Y_h hc 0 0) (dual_pair_Y_h hc 0 1))
    (fun s => (hc.symm.equivalent_pair_V_orthogonality s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem level_one_from_level_zero {z : M.F} (h₀ : G.pairwise_condition_abbreviation 0 z) (hV : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate G.V G.V' z) :
    G.pairwise_condition_abbreviation 1 z := by
  have o := dual_pair_predicate_holds G 0
  have k := G.reflexive_bounded_linear_combination_extremality
  have := (G.V_V_prime_orthogonal.bilinear_form_tau_equivalence z).1 hV
  rw [V, V', op_commutativity (G.f 0), op_commutativity (G.h 0), o.additive_pairing k.2.2.1 h₀,
    o.symm.additive_pairing k.2.2.2.symm h₀.symm] at this
  exact ((dual_pair_predicate_holds G 1).bilinear_form_tau_equivalence z).2 (by linarith [(o.bilinear_form_tau_equivalence z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem nonpositive_at_level {i : ℕ} {z : M.F} (h : G.pairwise_condition_abbreviation i z) :
    codimension_irreducible_component_dimension_3 (G.f i) (G.h i) z ≤ 0 := by
  rw [codimension_irreducible_component_dimension_3, ((dual_pair_predicate_holds G i).bilinear_form_tau_equivalence z).1 h, neg_zero]
theorem squared_distance_bound_orthogonal_family_cross_orthogonality [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (h₁ : structured_height_bound Y W Y₁)
    (h₂ : structured_height_bound W Y₂ Y) (v₁ : Φ.tree_node_tree_pullback_submodule 0 Y₁) (v₂ : Φ.tree_node_tree_pullback_submodule 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * codimension_irreducible_component_dimension_3 (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * p_adic_norm_formula (W.f 0)) ^ 2 := by
  have o := dual_pair_predicate_holds Y 0
  have kf := dual_pair_Y_f h₁.1.symm 0 0
  have uniform_zero_bound_2 := dual_pair_Y_h h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.between_add_closed o.mirror_point_n kf)
  have a₂ := v₂ (by rw [h₂.weight_dot_eq_quadratic.1]; exact o.between_add_closed o.mirror_point_n uniform_zero_bound_2)
  rw [h₁.2.1, op_commutativity (Y.f 0), o.between_add_n_identity kf] at a₁
  rw [h₂.weight_dot_eq_quadratic.1, op_commutativity (Y.f 0), o.between_add_n_identity uniform_zero_bound_2, (dual_pair_predicate_holds W 0).eq_norm_x] at a₂
  have n₁ := h₁.2.1 ▸ norm_sq_expansion (Y.f 0) (W.f 0)
  have n₂ := h₂.weight_dot_eq_quadratic.1 ▸ norm_sq_expansion (Y.f 0) (W.h 0)
  rw [(dual_pair_predicate_holds W 0).pairing_antisymmetry_row_update_invariants (dual_pair_Y_f h₁.1 0 0), (dual_pair_predicate_holds W 0).eq_norm_x] at n₂
  simp only [size_squared_decomposition hM, zero_mul, add_zero] at a₁ a₂
  rw [codimension_irreducible_component_dimension_3, hermitian_trace_form_symmetric Φ.H₀, hermitian_trace_form_symmetric Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * p_adic_norm_formula (W.f 0))]
theorem nonpositive_limit_coefficient {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
