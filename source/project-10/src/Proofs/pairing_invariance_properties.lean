module

public import Proofs.probabilistic_independence_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid G M}

theorem group_action_on_matroid.distance_invariant_under_action_scaled_grid_lattice (a : group_action_on_matroid G M) (g : G) (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_distance_matroid_filtration_valuation _ _ x y

theorem group_action_on_matroid.fixed_point_pairing_invariance {u : M.F} (hu : ∀ g, a.to_module_map g u = u) (g : G) (x : M.F) : inner_product_form (a.to_module_map g x) u = inner_product_form x u := by
  rw [← a.distance_invariant_under_action_scaled_grid_lattice g x u, hu]

theorem complementary_pair.exists_good_approximant (hc : complementary_pair a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) :
    ∃ (N : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A) (n n' : N.F),
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' ∧ norm_from_origin n = norm_from_origin u ∧ (∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x)) ∧
        ∀ x, inner_product_form (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x) n = -inner_product_form x u := by
  obtain ⟨N, φ, h, u', H_dominates_image, step_bound_transfer⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (add2_comm _ _).trans H_dominates_image, ?_, fun x t => (add_comm _ _).trans (step_bound_transfer x t), fun x => ?_⟩
  · rw [(dist_zero_characterization H_dominates_image).1, isometry_preserves_norm_probabilistic_independence_bounds_2]
  · have := (H_dominates_image.step_decomposition_iff _).1 (step_bound_transfer x)
    rw [preserves_distance_matroid_filtration_valuation] at this
    linarith

theorem complementary_pair.pairing_triangle_inequality (hc : complementary_pair a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) (x y : M.F) :
    inner_product_form (x ⊞₂ y) u ≤ inner_product_form x u + inner_product_form y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.exists_good_approximant hu
  have := inner_add_le_right n (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x) (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) y)
  simp only [← isometry_preserves_addition_matroid_filtration_valuation, dist_symm_normed_cone_structure n, e] at this
  linarith

theorem complementary_pair.pairing_ball_is_bounded (hc : complementary_pair a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) {t : ℝ} (ht : 0 ≤ t) :
    closed_convex_nonempty {x | inner_product_form x u ≤ t} := by
  refine ⟨isClosed_le (inner_continuous_normed_cone_structure_2.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.pairing_triangle_inequality hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← convex_combo_eq_nnnreal_smul x y hs, bregman_smul_left, bregman_smul_left, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show inner_product_form x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show inner_product_form y u ≤ t from hy) hs.1
  change inner_product_form (is_isometric_embedding_convex_comb x y s) u ≤ t
  linarith
end Central

section integral_generator_norm
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem transition_map_sends_basis_vector (i j : ℕ) : (swap_as_eventually_basis_fixing_element p i j).1 (e p i) = e p j := by
  rw [swap_as_eventually_basis_fixing_element, perm_action_on_basis_probabilistic_independence_bounds, Equiv.swap_apply_left]

theorem transition_map_preserves (i j : ℕ) : finite_support_shift (swap_as_eventually_basis_fixing_element p i j) (dual_eval_map p i) = dual_eval_map p j := by
  rw [swap_as_eventually_basis_fixing_element, perm_action_on_coeff, Equiv.swap_apply_left]

theorem full_equivalence_data.swap_action_on_f (X : full_equivalence_data a) (n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) (X.f 0) = X.f n := by
  rw [X.module_map_equiv _ _ (basis_ne_zero_x 0), transition_map_sends_basis_vector]

theorem full_equivalence_data.swap_action_on_h (X : full_equivalence_data a) (n : ℕ) : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) (X.h 0) = X.h n := by
  rw [X.module_map_eq _ _ (dual_basis_finite_support 0)]
  exact congrArg X.H (transition_map_preserves 0 n)

theorem eventually_basis_fixing_subgroup.exists_gl_mapping_infinity_to_u {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := linear_independent_implies_dual_functionals (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 boolean_component_weight)
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem full_equivalence_data.fixed_point_nonpositive_valuation (X : full_equivalence_data a) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) :
    (∀ v ≠ 0, inner_product_form (X.F v) u ≤ 0) ∧ inner_product_form (X.h 0) u ≤ 0 := by
  have norm := fun n => X.norm_squared_formula_bounded_linear_combination_extremality (Function.Embedding.refl ℕ) n
  refine ⟨fun v boolean_component_weight => ?_, sublinear_norm_implies_nonpositive (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := eventually_basis_fixing_subgroup.exists_gl_mapping_infinity_to_u boolean_component_weight
    rw [← X.module_map_equiv g _ (basis_ne_zero_x 0), group_action_on_matroid.fixed_point_pairing_invariance hu]
    refine sublinear_norm_implies_nonpositive (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.swap_action_on_f n, group_action_on_matroid.fixed_point_pairing_invariance hu]
  · rw [← X.swap_action_on_h n, group_action_on_matroid.fixed_point_pairing_invariance hu]

variable {w : M.F} (hw : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) w = w)
include hw

theorem action_agrees_on_generator_at_zero {g : eventually_basis_fixing_subgroup p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : finite_support_shift g (dual_eval_map p 0) = dual_eval_map p n) :
    a.to_module_map g w = a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := by
  obtain ⟨g', e⟩ := exists_preimage_under_shift_embedding ((swap_as_eventually_basis_fixing_element p 0 n)⁻¹ * g)
    ((swap_as_eventually_basis_fixing_element p 0 n).1.symm_apply_eq.2 (h.trans (transition_map_sends_basis_vector 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((swap_as_eventually_basis_fixing_element p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (transition_map_preserves 0 n) ((swap_as_eventually_basis_fixing_element p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (swap_as_eventually_basis_fixing_element p 0 n) g, group_action_on_matroid.action_map_mul, ← e, hw]

theorem action_composition_translation {g : eventually_basis_fixing_subgroup p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : finite_support_shift g (dual_eval_map p m) = dual_eval_map p n) :
    a.to_module_map g (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 m) w) = a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := by
  rw [← group_action_on_matroid.action_map_mul]
  exact action_agrees_on_generator_at_zero hw ((congrArg g.1 (transition_map_sends_basis_vector 0 m)).trans h)
    ((congrArg (finite_support_shift g) (transition_map_preserves 0 m)).trans h')

theorem orbit_sequence_is_cauchy : swap_isometry_property fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := fun i j =>
  ⟨a.to_module_map (swap_as_eventually_basis_fixing_element p i j), linear_map_is_isometry _ _, isometry_preserves_smul_matroid_filtration_valuation _ _, fun n =>
    action_composition_translation hw (perm_action_on_basis_probabilistic_independence_bounds _ _ n) (perm_action_on_coeff _ _ n)⟩

theorem limit_fixed_by_group_action (g : eventually_basis_fixing_subgroup p) :
    a.to_module_map g (swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w) = swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w := by
  refine (orbit_sequence_is_cauchy hw).canonical_center_isometry_fixed (linear_map_is_isometry _ _) ?_
  filter_upwards [g.2, eventually_basis_fixing_subgroup.gl_eventually_fixes_basis g] with n h h' using action_composition_translation hw h h'

theorem valuation_bound_one_step {z : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z) :
    inner_product_form z (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) w) ≤ inner_product_form z (swap_limit fun n => a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) w) := by
  rw [dist_symm_normed_cone_structure z (swap_limit _)]
  refine (orbit_sequence_is_cauchy hw).limit_preserves_ball_bound ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n) = swap_as_eventually_basis_fixing_element p 1 (n + 1) := reindex_hom_maps_generator nat_succ_embedding 0 n
  rw [← a.distance_invariant_under_action_scaled_grid_lattice (swap_as_eventually_basis_fixing_element p 1 (n + 1)), action_composition_translation hw (transition_map_sends_basis_vector 1 _) (transition_map_preserves 1 _), ← e, hz, dist_symm_normed_cone_structure]
end integral_generator_norm

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)

theorem approximation_structure_probabilistic_independence_bounds.valuation_of_phi_bounded (hc : complementary_pair a) (hΦ : Φ.filter_structure_shift_lift_convexity ε) {u : M.F} (hu : ∀ g, a.to_module_map g u = u) :
    inner_product_form Φ.interleaved_element_construction u ≤ ε * norm_from_origin u := by
  obtain ⟨hF, hH⟩ := X.fixed_point_nonpositive_valuation hu
  have h₀ : inner_product_form Φ.H₀ u ≤ ε * norm_from_origin u := by
    obtain ⟨N, φ, h, n, n', H_dominates_image, norm, step_bound_transfer, e⟩ := hc.exists_good_approximant hu
    have pos := hΦ N φ h n n' H_dominates_image step_bound_transfer
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -inner_product_form (X.F (one_point_to_finsupp s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (one_point_map_nonzero_probabilistic_independence_bounds s))
    linarith
  have hb : inner_product_form Φ.b u ≤ ε * norm_from_origin u := by
    refine Φ.depends_on_union_smul.limit_in_closed_set (hc.pairing_ball_is_bounded hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (norm_nonneg_normed_cone_structure_2 u)))
      (.of_forall fun n => ?_)
    have e : a.to_module_map (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.module_map_eq _ _ (basis_ne_zero_x 0), transition_map_sends_basis_vector]
    rwa [Set.mem_ofPred_eq, ← e, group_action_on_matroid.fixed_point_pairing_invariance hu]
  have := hc.pairing_triangle_inequality hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [bregman_smul_left] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem approximation_structure_probabilistic_independence_bounds.psi_component_invariant {ε' : ℝ} (Ψ : approximation_structure_probabilistic_independence_bounds X.global_map ε') (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) Ψ.interleaved_element_construction = Ψ.interleaved_element_construction := by
  have := Ψ.group_action_fixes (galois_action_hom p g)
  rwa [group_action_on_matroid.comp_coe_2, galois_action_compat_embedding, galois_action_involutive] at this

end entropy_decomposition_determinant.probabilistic_independence_bounds
