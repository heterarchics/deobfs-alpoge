module

public import Proofs.gauss_sum_one_point_action_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform

def onepoint_action (u w : finsupp_zmod_p p) (s : OnePoint (ZMod p)) : finsupp_zmod_p p := s.elim w fun t => u + t • w
theorem onepoint_eq_action_decomposition (v : finsupp_zmod_p p) : param_to_point v = onepoint_action (e p 0) (lmap_domain_finsupp nat_succ_embedding v) := funext fun s => by cases s <;> rfl
theorem eq_action_of_basis : one_point_to_finsupp = onepoint_action (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem zero_eq_x : param_to_point (e p 0) = one_point_to_finsupp := by rw [onepoint_eq_action_decomposition, eq_action_of_basis, embed_shift_commutes, nat_succ_embedding_apply]
theorem at_zero_is_e0 : one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [one_point_to_finsupp]
theorem gl_action_commutes_with_onepoint (g : eventually_basis_fixing_subgroup p) (u w : finsupp_zmod_p p) (s) : g.1 (onepoint_action u w s) = onepoint_action (g.1 u) (g.1 w) s := by
  cases s <;> simp [onepoint_action]
theorem at_zero_of_transformed (v : finsupp_zmod_p p) : dual_eval_map p 0 (lmap_domain_finsupp nat_succ_embedding v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem onepoint_nonzero_of_nonzero {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (s) : param_to_point v s ≠ 0 := by
  cases s with
  | infty => exact fun h => boolean_component_weight (embed_injective_probabilistic_independence_bounds nat_succ_embedding (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [param_to_point, at_zero_of_transformed] using congrArg (dual_eval_map p 0) h
theorem exists_gl_mapping_infinity_to_u {u : finsupp_zmod_p p} {i : ℕ} (h : dual_eval_map p i u = 1) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![u] ![dual_eval_map p i] (by simp [dual_basis_finite_support]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem exists_gl_mapping_infinity_to_onepoint (s : OnePoint (ZMod p)) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s := by
  cases s with
  | infty => exact exists_gl_mapping_infinity_to_u (i := 1) (by simp [one_point_to_finsupp])
  | coe s => exact exists_gl_mapping_infinity_to_u (i := 0) (by simp [one_point_to_finsupp])
theorem exists_gl_mapping_two_points {u w : finsupp_zmod_p p} {i k : ℕ} (h₁ : dual_eval_map p i u = 1) (h₂ : dual_eval_map p i w = 0) (h₃ : dual_eval_map p k u = 0)
    (h₄ : dual_eval_map p k w = 1) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![u, w] ![dual_eval_map p i, dual_eval_map p k] (by simp [dual_basis_finite_support])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem inverse_gl_commutes_with_onepoint (g : eventually_basis_fixing_subgroup p) (v : finsupp_zmod_p p) (s) : (reindex_hom_x p nat_succ_embedding g).1 (param_to_point v s) = param_to_point (g.1 v) s := by
  rw [onepoint_eq_action_decomposition, onepoint_eq_action_decomposition, gl_action_commutes_with_onepoint, reindex_hom_intertwines_embed, reindex_hom_fixes_outside_range nat_succ_embedding g (by simp)]

theorem three_distinct_points_exist (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem exists_gl_scaling_fixing_infinity {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem exists_gl_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem weighted_commutes_with_renaming (s : OnePoint (ZMod p)) : ∃ (g : eventually_basis_fixing_subgroup p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : full_equivalence_data a) c, a.to_module_map g (Y.F (one_point_to_finsupp c)) = Y.F (one_point_to_finsupp (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := three_distinct_points_exist ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := three_distinct_points_exist s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := eventually_basis_fixing_subgroup.gl_triple_existence_with_permutation h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.module_map_equiv g _ (one_point_map_nonzero_probabilistic_independence_bounds c), eq, Y.F_nnreal_smul r _ hr, hπ]

variable (X : full_equivalence_data a)
theorem action_fixes_f_zero (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (X.f 0) = X.f 0 := by
  rw [f, X.module_map_equiv _ _ (basis_ne_zero_x 0), reindex_hom_fixes_outside_range nat_succ_embedding g (by simp)]
theorem action_fixes_h_zero (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (X.h 0) = X.h 0 :=
  (X.module_map_eq _ _ (dual_basis_finite_support 0)).trans (congrArg X.H (reindex_hom_fixes_shift_outside_range nat_succ_embedding g (by simp)))
theorem swap_action_on_f (i k n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.module_map_equiv _ _ (basis_ne_zero_x n), swap_as_eventually_basis_fixing_element, perm_action_on_basis_probabilistic_independence_bounds]
theorem swap_action_on_h (i k n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.module_map_eq _ _ (dual_basis_finite_support n)).trans (congrArg X.H (perm_action_on_coeff _ _ n))
theorem scaling_gl2_compat_F {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : finsupp_zmod_p p) (s) :
    X.F (param_to_point (r • v) s) = X.F (param_to_point v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, param_to_point, _root_.map_smul, X.F_nnreal_smul r _ hr]
  | coe s => simp only [h₂, param_to_point, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem negation_swap_compat {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.global_map.midpoint_def s) = X.midpoint_def (γ • s) := by
  have form := nonzero_finsupp_maps_to_qualifying_linear_map (one_point_map_nonzero_probabilistic_independence_bounds s)
  have vec := choose_preimage_nonzero (bilinear_form_is_unit s)
  rw [midpoint_def, midpoint_def, swap_F_eq, swap_H_eq X (bilinear_form_is_unit s), group_action_on_matroid.to_module_map, isometry_preserves_smul_matroid_filtration_valuation, isometry_preserves_addition_matroid_filtration_valuation, add2_comm]
  change _ • (a.to_module_map _ _ ⊞₂ a.to_module_map _ _) = _
  rw [X.module_map_equiv _ _ vec, X.module_map_eq _ _ form]
  have he (n) : (swap_as_eventually_basis_fixing_element p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := perm_action_on_basis_probabilistic_independence_bounds _ _ n
  have hs (n) : dual_eval_map p n ∘ₗ (swap_as_eventually_basis_fixing_element p 0 1).1.symm.toLinearMap = dual_eval_map p (Equiv.swap 0 1 n) := perm_action_on_coeff _ _ n
  cases s with
  | infty => simp [h₁, one_point_to_finsupp, one_point_to_dual, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 1) h
    have vec : choose_preimage_of_linear_map (one_point_to_dual (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← choose_preimage_involutive_on_nonzero ne, finsupp_to_linear_map_additive, pairing_smul_left_probabilistic_independence_bounds, pairing_smul_left_probabilistic_independence_bounds, pairing_basis_elem, pairing_basis_elem, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.F_nnreal_smul (-1) (one_point_to_finsupp _) neg, ← X.H_nnreal_smul (-1) (one_point_to_dual _) neg]
    simp [one_point_to_finsupp, one_point_to_dual, he, hs, finsupp_to_linear_map_additive, pairing_smul_left_probabilistic_independence_bounds, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem f_zero_in (i : ℕ) : X.pairwise_condition_abbreviation 0 (X.f i) := by
  refine X.equiv_relation_reflexive.equiv_f_v_orthogonality (dual_basis_finite_support 0) (by simp) (basis_ne_zero_x i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem h_zero_in (i : ℕ) : X.pairwise_condition_abbreviation 0 (X.h i) := by
  refine X.equiv_relation_reflexive.equiv_h_psi_orthogonality (dual_basis_finite_support 0) (by simp) (dual_basis_finite_support i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem f0_h0_fi_relation (i : ℕ) : sieve_parameter_conditions (X.f 0) (X.h 0) (X.f i) := (X.H_dominates_image.step_decomposition_iff _).1 (f_zero_in X i)
theorem f0_h0_hi_relation (i : ℕ) : sieve_parameter_conditions (X.f 0) (X.h 0) (X.h i) := (X.H_dominates_image.step_decomposition_iff _).1 (h_zero_in X i)
theorem pairwise_condition_holds_for_V : X.pairwise_condition_abbreviation 0 X.V := (X.H_dominates_image.step_decomposition_iff _).2 (sieve_parameter_conditions.box X.H_dominates_image (f0_h0_fi_relation X 0) (f0_h0_fi_relation X 1))
theorem pairwise_condition_holds_for_V_prime : X.pairwise_condition_abbreviation 0 X.V' := (X.H_dominates_image.step_decomposition_iff _).2 (sieve_parameter_conditions.box X.H_dominates_image (f0_h0_hi_relation X 0) (f0_h0_hi_relation X 1))
theorem V_Vprime_F_relation (s) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels X.V X.V' (X.F (one_point_to_finsupp s)) := (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).2.1
theorem V_Vprime_f0_relation : sieve_parameter_conditions X.V X.V' (X.f 0) := by
  have := V_Vprime_F_relation X (0 : ZMod p)
  rw [at_zero_is_e0] at this
  exact (X.v_and_v_prime_orthogonal.step_decomposition_iff _).1 this
theorem V_Vprime_h0_relation : sieve_parameter_conditions X.V X.V' (X.h 0) := (X.v_and_v_prime_orthogonal.step_decomposition_iff _).1 (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices OnePoint.infty).2.2
theorem f_one_eq_h_zero_join_V : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [add2_comm, V, add2_comm (X.f 0), sieve_parameter_conditions.relation_descend X.H_dominates_image (f0_h0_fi_relation X 1)]
theorem h_one_eq_f_zero_join_Vprime : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [add2_comm, V', add2_comm (X.h 0), sieve_parameter_conditions.relation_descend ((add2_comm _ _).trans X.H_dominates_image) (f0_h0_hi_relation X 1).symm]
theorem pairing_with_V_is_zero (s) : inner_product_form X.V (X.midpoint_def s) = 0 := by
  have par (s) : sieve_parameter_conditions X.V X.V' (X.midpoint_def s) := (X.v_and_v_prime_orthogonal.step_decomposition_iff _).1 (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).1
  have pair {s t} (h : s ≠ t) : inner_product_form X.V (X.midpoint_def s) + inner_product_form X.V (X.midpoint_def t) = 0 := by
    rw [← sieve_parameter_conditions.norm_add_distrib X.v_and_v_prime_orthogonal (par s) (par t), show X.midpoint_def s ⊞₂ X.midpoint_def t = 0 from X.point_subspaces_orthogonal h, inner_zero_left_normed_cone_structure_2]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := three_distinct_points_exist s
  linarith [pair h₁, pair h₂, pair h₃]
theorem pairing_F_with_V_eq_square (s) : inner_product_form (X.F (one_point_to_finsupp s)) X.V = norm_from_origin (X.f 0) ^ 2 := by
  have par : sieve_parameter_conditions X.V X.V' (X.midpoint_def s) := (X.v_and_v_prime_orthogonal.step_decomposition_iff _).1 (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).1
  have h_norm_sq : norm_from_origin X.V ^ 2 = 2 * norm_from_origin (X.f 0) ^ 2 := by
    rw [V, norm_add_sq_x, X.inner_product_zero, X.square_of_F_d (basis_ne_zero_x 1)]; ring
  rw [← (X.point_decomposition_via_midpoint s).1, dist_symm_normed_cone_structure, sieve_parameter_conditions.norm_add_distrib X.v_and_v_prime_orthogonal par ((zero_mem_congruence_set X.v_and_v_prime_orthogonal).smul _), pairing_with_V_is_zero,
    bregman_smul_right, inner_self_eq_norm_sq_normed_cone_structure_2, h_norm_sq]
  push_cast; ring
theorem pairing_F_with_f_two_is_zero (s) : inner_product_form (X.F (one_point_to_finsupp s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = one_point_to_finsupp s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact exists_gl_mapping_two_points (i := 1) (k := 2) (by simp [one_point_to_finsupp]) (by simp) (by simp [one_point_to_finsupp]) (by simp)
    | coe s => exact exists_gl_mapping_two_points (i := 0) (k := 2) (by simp [one_point_to_finsupp]) (by simp) (by simp [one_point_to_finsupp]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.module_map_equiv _ _ (basis_ne_zero_x 0), ← X.module_map_equiv _ _ (basis_ne_zero_x 1), group_action_on_matroid.to_module_map, group_action_on_matroid.to_module_map, preserves_distance_matroid_filtration_valuation, X.inner_product_zero]
theorem pairing_F_with_h_two_is_zero (s) : inner_product_form (X.F (one_point_to_finsupp s)) (X.h 2) = 0 := by
  classical
  rw [h, X.equiv_relation_reflexive.f_h_cross_invariant (dual_basis_finite_support 2) (one_point_map_nonzero_probabilistic_independence_bounds s), ite_eq_left (by cases s <;> simp [one_point_to_finsupp])]

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
