module

public import Proofs.quadratic_embedding_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid G M}

theorem group_action_on_matroid.distance_invariant_under_action_scaled_grid_lattice (a : group_action_on_matroid G M) (g : G) (x y : M.F) : fin_sum_inclusion (a.to_module_map g x) (a.to_module_map g y) = fin_sum_inclusion x y :=
  preserves_inner_product _ _ x y

theorem group_action_on_matroid.fixed_vector_inner_product_invariance {u : M.F} (hu : ∀ g, a.to_module_map g u = u) (g : G) (x : M.F) :
    fin_sum_inclusion (a.to_module_map g x) u = fin_sum_inclusion x u := by
  rw [← a.distance_invariant_under_action_scaled_grid_lattice g x u, hu]

theorem complementary_pair.exists_complement_with_bounds (hc : complementary_pair a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) :
    ∃ (N : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := N) (φ.app ι A) = finite_strict_complete_distance.theta_log_map A) (n n' : N.F),
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' ∧ p_adic_norm_formula n = p_adic_norm_formula u ∧ (∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) x)) ∧
        ∀ x, fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) x) n = -fin_sum_inclusion x u := by
  obtain ⟨N, φ, h, v, boolean_component_weight, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) u, boolean_component_weight.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(antipodal_properties boolean_component_weight).1, isometry_preserves_norm_probabilistic_independence_bounds_4]
  · linarith [(boolean_component_weight.bilinear_form_tau_equivalence _).1 (hk x), preserves_inner_product φ (h Unit) x u]

theorem complementary_pair.inner_product_triangle_ineq_fixed (hc : complementary_pair a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) (x y : M.F) :
    fin_sum_inclusion (x ⊞₂ y) u ≤ fin_sum_inclusion x u + fin_sum_inclusion y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.exists_complement_with_bounds hu
  have hs := hn.bilinear_addition_formula (hk x) (hk y)
  simp only [← map_preserves_addition_matroid_filtration_valuation, hermitian_trace_form_symmetric n, hip] at hs
  linarith

theorem complementary_pair.sublevel_set_convex (hc : complementary_pair a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) {t : ℝ}
    (ht : 0 ≤ t) : closed_convex_nonempty {x | fin_sum_inclusion x u ≤ t} := by
  refine ⟨isClosed_le (by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [geodesic_eq_op x y hs]
  refine (hc.inner_product_triangle_ineq_fixed hu _ _).trans ?_
  rw [inner_smul_left_nnreal, inner_smul_left_nnreal, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section integral_generator_norm
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem transition_map_sends_basis (i j : ℕ) : (swap_as_eventually_basis_fixing_element p i j).1 (e p i) = e p j := by
  simp [swap_as_eventually_basis_fixing_element]

theorem transition_map_compatibility (i j : ℕ) : twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p i j) (dual_eval_map p i) = dual_eval_map p j := by
  simp [swap_as_eventually_basis_fixing_element]

theorem full_equivalence_data.swap_action_on_X_f (X : full_equivalence_data a) (n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) (X.f 0) = X.f n := by
  rw [X.module_map_equiv _ _ (basis_ne_zero_x 0), transition_map_sends_basis]

theorem full_equivalence_data.swap_action_on_h (X : full_equivalence_data a) (n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) (X.h 0) = X.h n :=
  (X.module_map_eq _ _ (basis_vector_is_finite_support 0)).trans (congrArg X.H (transition_map_compatibility 0 n))

theorem eventually_basis_fixing_subgroup.galois_element_from_unit_valuation {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := dual_basis_exists_for_independent (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 boolean_component_weight)
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem full_equivalence_data.invariant_element_valuation_bound (X : full_equivalence_data a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) :
    (∀ v ≠ 0, fin_sum_inclusion (X.F v) u ≤ 0) ∧ fin_sum_inclusion (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, fin_sum_inclusion (X.F v) u = fin_sum_inclusion (X.f 0) u := fun v boolean_component_weight => by
    obtain ⟨g, rfl⟩ := eventually_basis_fixing_subgroup.galois_element_from_unit_valuation boolean_component_weight
    rw [← X.module_map_equiv g _ (basis_ne_zero_x 0), group_action_on_matroid.fixed_vector_inner_product_invariance hu]
  have hf := nonpositive_limit_under_growth_bound (fun n => (X.norm_squared_embedding_identity (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (basis_ne_zero_x _)).ge
  refine ⟨fun v boolean_component_weight => (hF v boolean_component_weight).trans_le hf, nonpositive_limit_under_growth_bound (ξ := u)
    (fun n => (X.norm_squared_embedding_identity (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ fin_sum_inclusion (X.h i) u
  rw [← X.swap_action_on_h i, group_action_on_matroid.fixed_vector_inner_product_invariance hu]

variable {w : M.F} (hw : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) w = w)
include hw

theorem action_congruence_at_index {g : eventually_basis_fixing_subgroup p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : twist_by_subgroup_element g (dual_eval_map p 0) = dual_eval_map p n) : a.to_module_map g w = a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := by
  have fix : ∀ k : eventually_basis_fixing_subgroup p, k.1 (e p 0) = e p 0 → twist_by_subgroup_element k (dual_eval_map p 0) = dual_eval_map p 0 →
      a.to_module_map k w = w := fun k h₁ h₂ => (exists_lift_through_embedding k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (swap_as_eventually_basis_fixing_element p 0 n * swap_as_eventually_basis_fixing_element p 0 n) (by simp [swap_as_eventually_basis_fixing_element, LinearEquiv.mul_apply])
    (by change twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 0 n) (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 0 n) (dual_eval_map p 0)) = _; simp [swap_as_eventually_basis_fixing_element])
  have hg := fix (swap_as_eventually_basis_fixing_element p 0 n * g) (by simp [swap_as_eventually_basis_fixing_element, LinearEquiv.mul_apply, h])
    (by change twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 0 n) (twist_by_subgroup_element g (dual_eval_map p 0)) = _; rw [h']; simp [swap_as_eventually_basis_fixing_element])
  rw [group_action_on_matroid.group_action_mul_group_action_on_filtration] at hs hg
  exact (linear_map_is_isometry _ _).injective (hg.trans hs.symm)

theorem action_composition_congruence {g : eventually_basis_fixing_subgroup p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : twist_by_subgroup_element g (dual_eval_map p m) = dual_eval_map p n) :
    a.to_module_map g (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 m) w) = a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := by
  rw [← group_action_on_matroid.group_action_mul_group_action_on_filtration]
  exact action_congruence_at_index hw (by simp [swap_as_eventually_basis_fixing_element, LinearEquiv.mul_apply, h])
    (by change twist_by_subgroup_element g (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 0 m) (dual_eval_map p 0)) = _; simp [swap_as_eventually_basis_fixing_element, h'])

theorem swap_symmetric_sequence_from_module_action : swap_symmetric_sequence fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := fun i j =>
  ⟨a.to_module_map (swap_as_eventually_basis_fixing_element p i j), linear_map_is_isometry _ _, map_preserves_smul _ _,
    fun _ => action_composition_congruence hw (by simp [swap_as_eventually_basis_fixing_element]) (by simp [swap_as_eventually_basis_fixing_element])⟩

theorem action_fixes_limit_sequence (g : eventually_basis_fixing_subgroup p) :
    a.to_module_map g (swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w) = swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := by
  refine (swap_symmetric_sequence_from_module_action hw).isometry_fixes_chebyshev_center (linear_map_is_isometry _ _) ?_
  filter_upwards [g.2, eventually_basis_fixing_subgroup.g_fixes_basis_eventually g] with n h₁ h₂
  exact action_composition_congruence hw h₁ h₂

theorem valuation_inequality_step_vs_limit {z : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z) :
    fin_sum_inclusion z (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) w) ≤ fin_sum_inclusion z (swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w) := by
  rw [hermitian_trace_form_symmetric, hermitian_trace_form_symmetric z]
  refine (swap_symmetric_sequence_from_module_action hw).limit_lower_bound_eventually (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.to_module_map (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 k)) (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) w) =
      a.to_module_map (swap_as_eventually_basis_fixing_element p 0 (k + 1)) w :=
    action_composition_congruence hw (by rw [restriction_transvection]; simp [swap_as_eventually_basis_fixing_element]) (by rw [restriction_transvection]; simp [swap_as_eventually_basis_fixing_element])
  change _ = fin_sum_inclusion (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 (k + 1)) w) z
  rw [← hk, ← group_action_on_matroid.distance_invariant_under_action_scaled_grid_lattice a (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 k)) (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) w) z, hz]

end integral_generator_norm

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)

theorem approximation_structure_probabilistic_independence_bounds.epsilon_bound_for_invariant (hc : complementary_pair a) (hΦ : Φ.filter_structure_shift_lift_convexity ε) {u : M.F}
    (hu : ∀ g, a.to_module_map g u = u) : fin_sum_inclusion Φ.reindex_family_via_equiv_structure_transfer_via_reindexing u ≤ ε * p_adic_norm_formula u := by
  obtain ⟨N, φ, h, n, n', hn, norm_sq_eq_4, hk, hip⟩ := hc.exists_complement_with_bounds hu
  have hX := X.invariant_element_valuation_bound hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, norm_sq_eq_4, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, fin_sum_inclusion (X.F (one_point_to_finsupp s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (one_point_embedding_nonzero s)
  have hm : ∀ m, fin_sum_inclusion (Φ.H (e p m)) u ≤ ε * p_adic_norm_formula u := fun m => by
    rw [← transition_map_sends_basis 0 m, ← Φ.module_map_eq _ _ (basis_ne_zero_x 0), group_action_on_matroid.fixed_vector_inner_product_invariance hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : fin_sum_inclusion Φ.b u ≤ ε * p_adic_norm_formula u :=
    Φ.H_property.center_in_closed_convex_set (hc.sublevel_set_convex hu (mul_nonneg hε (norm_nonneg_normed_cone_structure_3 u))) (Eventually.of_forall hm)
  refine (hc.inner_product_triangle_ineq_fixed hu _ _).trans ?_
  rw [inner_smul_left_nnreal]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem approximation_structure_probabilistic_independence_bounds.action_fixes_Psi_component {ε' : ℝ} (Ψ : approximation_structure_probabilistic_independence_bounds X.dual_rep ε') (g : eventually_basis_fixing_subgroup p) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing = Ψ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  have hΨ := Ψ.action_fixes (delta_i p g)
  rwa [group_action_on_matroid.comp_coe_x, explicit_lift_commutes_with_embedding, galois_action_involutive] at hΨ

end entropy_decomposition_determinant.probabilistic_independence_bounds
