module

public import Proofs.one_point_gauss_lift
public import Proofs.jordan_block_expansion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K}
namespace one_point_action_gl_transform

section indexing_map_density_and_fiber_bounds
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem onepoint_image_card_eq_k : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem one_point_zmod_sum_const (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, onepoint_image_card_eq_k, nsmul_eq_mul]; push_cast; ring
theorem embedding_eval_at_s (z : OnePoint (ZMod p) → M.F) (s) : lift_along_embedding p z (proportional_entries_from (K := K) p s) = z s := by
  simp only [lift_along_embedding]; rw [Function.leftInverse_invFun (proportional_entries_from (K := K) p).injective s]
theorem sum_over_one_point_K_via_embedding {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ one_point_embedding_finset p K, F v = ∑ s, F (proportional_entries_from p s) :=
  Finset.sum_map _ _ _
theorem prop_holds_on_one_point_K_via_embedding {P : OnePoint K → Prop} (h : ∀ s, P (proportional_entries_from p s)) : ∀ v ∈ one_point_embedding_finset p K, P v :=
  fun _ boolean_component_weight => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight; exact h s
theorem embed_zero_teichmuller_lift_aggregation : proportional_entries_from p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem ring_hom_preserves_infinity : proportional_entries_from p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem is_rat_int_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    proportional_entries_from (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • proportional_entries_from (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem one_point_K_image_card : (one_point_embedding_finset p K).card = p + 1 := by
  simp only [one_point_embedding_finset, Finset.card_map, Finset.card_univ, onepoint_image_card_eq_k]
end indexing_map_density_and_fiber_bounds

variable (z z' : OnePoint (ZMod p) → M.F)
theorem z_eq_finSum_composition : lift_to_probabilistic_independence_bounds z = omega_comap p (one_point_embedding_finset p K) (lift_along_embedding p z) := rfl
theorem eq_one_point_action_gl_transform (t : OnePoint K) : (lift_to_probabilistic_independence_bounds z).box_sum_over_finite_set t = evaluate_at_infty z t := limit_component_identity p _ _ t
theorem holds_for_embedding_data : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (one_point_embedding_finset p K) (lift_along_embedding p z) (lift_to_probabilistic_independence_bounds z) := limit_satisfies_property p _ _
theorem of_eq_one_point_action_gl_transform : p_adic_norm_formula (lift_to_probabilistic_independence_bounds z) = norm_at_infty z := circumcenter_eq_via_one_point p _ _ OnePoint.infty
theorem sum_formula_one_point_action_gl_transform (ξ : linear_recurrence_and_polynomial_bounds p M) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (one_point_embedding_finset p K) (lift_along_embedding p z) ξ = ∑ s, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from p s) (z s) ξ - ξ.digit_weighted_with_piecewise_gamma := by
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration; rw [sum_over_one_point_K_via_embedding]; simp only [embedding_eval_at_s]
theorem product_dist_bound_one_point_action_gl_transform : dist (lift_to_probabilistic_independence_bounds z) (lift_to_probabilistic_independence_bounds z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_over_one_point_K_via_embedding, embedding_eval_at_s] using (holds_for_embedding_data z).limit_is_lipschitz (holds_for_embedding_data z')
theorem le_sum_x : norm_at_infty z ≤ ∑ s, p_adic_norm_formula (z s) := by
  have h := norm_sum_le_sum_norm_probabilistic_independence_bounds p (one_point_embedding_finset p K) (lift_along_embedding p z) OnePoint.infty
  simp only [sum_over_one_point_K_via_embedding, embedding_eval_at_s] at h; exact h
theorem norm_le_sum_dist : norm_at_infty z ≤ norm_at_infty z' + ∑ s, dist (z s) (z' s) := by
  rw [← of_eq_one_point_action_gl_transform z, ← of_eq_one_point_action_gl_transform z']; unfold p_adic_norm_formula
  linarith [dist_triangle (lift_to_probabilistic_independence_bounds z) (lift_to_probabilistic_independence_bounds z') 0, product_dist_bound_one_point_action_gl_transform z z']
theorem valuation_sum_decomposition_one_point_action_gl_transform (t : OnePoint K) : (evaluate_at_infty z t).step_mean = ∑ s, (z s).step_mean := by
  have h := sum_component p (one_point_embedding_finset p K) (lift_along_embedding p z) t
  simp only [sum_over_one_point_K_via_embedding, embedding_eval_at_s] at h; exact h
theorem norm_sum_bound_one_point_action_gl_transform (y : M.F) : ∑ s, fin_sum_inclusion (z s) y ≤ fin_sum_inclusion (lift_to_probabilistic_independence_bounds z) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ y) := by
  have h := (holds_for_embedding_data z).le (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ y) (by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero])
  rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, sum_over_one_point_K_via_embedding] at h; simp only [embedding_eval_at_s] at h
  exact h.trans_eq (hermitian_trace_form_symmetric _ _)
theorem aggregation_commutes_with_hom (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    lift_to_probabilistic_independence_bounds (fun s => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z s)) = (lift_to_probabilistic_independence_bounds z).hom φ hφ :=
  functoriality_under_hom p _ _ φ hφ
theorem aggregation_gl_action_equivariance [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    lift_to_probabilistic_independence_bounds (fun s => z (γ • s)) = (lift_to_probabilistic_independence_bounds z).gamma_order_equiv (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun t => ?_
  rw [martingale_type_via_monotone_linear_growth.gl_action_on, eq_one_point_action_gl_transform, eq_one_point_action_gl_transform]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • proportional_entries_from (K := K) p u = proportional_entries_from p (γ⁻¹ • u) := fun u => by rw [is_rat_int_smul, map_inv]
  have h_zero_locus_prop : (one_point_embedding_finset p K).image (γ' • ·) = one_point_embedding_finset p K := by
    ext v
    simp only [one_point_embedding_finset, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, boolean_component_weight⟩ => ⟨γ • u, by rw [is_rat_int_smul, hu, boolean_component_weight]⟩,
      fun ⟨u, hu⟩ => ⟨proportional_entries_from p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← is_rat_int_smul, smul_inv_smul, hu]⟩⟩
  have h := sum_gl_invariant p (one_point_embedding_finset p K) (lift_along_embedding p fun s => z (γ • s)) t γ'
  rw [h_zero_locus_prop] at h
  refine h.symm.trans (sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [hinv, embedding_eval_at_s, smul_inv_smul]; exact (embedding_eval_at_s z u).symm
theorem aggregation_add_smul {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z s)) (t : ℝ≥0) :
    lift_to_probabilistic_independence_bounds (fun s => z s ⊞₂ t • n) = lift_to_probabilistic_independence_bounds z ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (((p + 1) * t) • n) := by
  have h := circumcenter_scaled_sum_decomposition p (one_point_embedding_finset p K) (lift_along_embedding p z) hn
    (prop_holds_on_one_point_K_via_embedding fun s => by rw [embedding_eval_at_s]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, one_point_K_image_card, nsmul_eq_mul] at h; push_cast at h; exact h
theorem construction_add_smul {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    evaluate_at_infty (fun s => z s ⊞₂ t • n) v = evaluate_at_infty z v ⊞₂ ((p + 1) * t) • n := by
  have h := sum_add_smul_eq p (one_point_embedding_finset p K) (lift_along_embedding p z) v hn
    (prop_holds_on_one_point_K_via_embedding fun s => by rw [embedding_eval_at_s]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, one_point_K_image_card, nsmul_eq_mul] at h; push_cast at h; exact h
theorem height_invariant_under_gl2_action (γ : GL (Fin 2) (ZMod p)) : norm_at_infty (fun s => z (γ • s)) = norm_at_infty z :=
  probabilistic_independence_bounds.height_invariant_under_gl2_action γ z
theorem norm_morphism_invariant (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    norm_at_infty (fun s => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z s)) = norm_at_infty z :=
  height_invariant_under_homomorphism φ hφ z

omit [Infinite K] in
theorem projection_fixes_agreement_point (c : pair_with_step_bound M) {y : M.F} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' y) : c.map_gen_x.to_module_map y = y :=
  step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => by rw [finite_strict_complete_distance.chain_transfer_class.step_eval_eq]; exact c.comap_unit_eq_self (h a)
omit [Infinite K] in
theorem pair_transport_exists (c : pair_with_step_bound M) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    ∃ c' : pair_with_step_bound N, c'.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z ∧ c'.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z, finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z', c.R, finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation φ hφ c.weight_inverse_exists,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [finite_strict_complete_distance.isometry_step_commutes]
  · rw [h₁ a]
  · rw [h₂, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3]
  · rw [h₃, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3]
theorem projection_commutes_with_morphism (c : pair_with_step_bound M) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') (y : M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ hφ (c.map_gen_x.to_module_map y) = c'.map_gen_x.to_module_map (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) := by
  have e : (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.one_2 K) y).hom φ hφ = martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) :=
    step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)
  have h := martingale_type_via_monotone_linear_growth.compatible_with_hom (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.one_2 K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, martingale_type_via_monotone_linear_growth.proj_map_of_embedded, martingale_type_via_monotone_linear_growth.proj_map_of_embedded, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M)
theorem cocycle_gl_action_equivariance (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (lift_to_probabilistic_independence_bounds fun s => z (γ • s)).proj_map_x j (proportional_entries_from p u) c = (lift_to_probabilistic_independence_bounds z).proj_map_x j (proportional_entries_from p (γ • u)) c := by
  classical
  rw [aggregation_gl_action_equivariance, martingale_type_via_monotone_linear_growth.bilinear_gl_action_equiv, is_rat_int_smul]
theorem commutes_with_morphism (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
    (c' : pair_with_step_bound N) (hz : c'.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') :
    finite_strict_complete_distance.lift_filter_from_submodule φ hφ ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) =
      (lift_to_probabilistic_independence_bounds fun s => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z s)).proj_map_x j s c' := by
  rw [aggregation_commutes_with_hom z φ hφ, martingale_type_via_monotone_linear_growth.compatible_with_hom _ _ _ _ φ hφ c' hz hz']
theorem cocycle_value_at_infinity : ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c).measure_m_equals_opaque_constant = (evaluate_at_infty z OnePoint.infty).measure_m_equals_opaque_constant := by
  rw [martingale_type_via_monotone_linear_growth.proj_map_norm_preserved, ← eq_one_point_action_gl_transform, martingale_type_via_monotone_linear_growth.projection_of_projection]
theorem preserves_norm : p_adic_norm_formula ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) = norm_at_infty z := by
  rw [martingale_type_via_monotone_linear_growth.proj_map_val_preserved, of_eq_one_point_action_gl_transform]
variable {c}
omit [Algebra (ZMod p) K] in
theorem norm_bound_via (ξ : linear_recurrence_and_polynomial_bounds p M) {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' y) :
    fin_sum_inclusion ξ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ y) ≤ fin_sum_inclusion (ξ.proj_map_x j s c) y := by
  simpa only [martingale_type_via_monotone_linear_growth.proj_map_of_embedded, projection_fixes_agreement_point c hy] using martingale_type_via_monotone_linear_growth.monotone_under_transform ξ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ y) j s c
theorem sum_norm_bound_via {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' y) :
    ∑ s, fin_sum_inclusion (z s) y ≤ fin_sum_inclusion ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) y :=
  (norm_sum_bound_one_point_action_gl_transform z y).trans (norm_bound_via j s (lift_to_probabilistic_independence_bounds z) hy)
variable {z} {n n' : M.F}
theorem eval_sum_decomposition_one_point_action_gl_transform (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z s))
    (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' n) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' n') :
    fin_sum_inclusion ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) n = ∑ s, fin_sum_inclusion (z s) n ∧
      fin_sum_inclusion (lift_to_probabilistic_independence_bounds z) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ n) = ∑ s, fin_sum_inclusion (z s) n ∧ valid_params_probabilistic_independence_bounds n n' ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) := by
  have : ∑ s, fin_sum_inclusion (z s) n + ∑ s, fin_sum_inclusion (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.bilinear_form_tau_equivalence (z u)).1 (hk u)
  have := sum_norm_bound_via z j s h₁
  have := sum_norm_bound_via z j s h₂
  have := hn.determinant_increases_distance ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c)
  have := norm_bound_via j s (lift_to_probabilistic_independence_bounds z) h₁
  have := norm_sum_bound_one_point_action_gl_transform z n
  refine ⟨by linarith, by linarith, ?_⟩
  change fin_sum_inclusion _ n + fin_sum_inclusion _ n' = 0; linarith
theorem shift_invariance_of_constructed_object (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z s))
    (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' n) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' n') (t : ℝ≥0) :
    (lift_to_probabilistic_independence_bounds fun s => z s ⊞₂ t • n).proj_map_x j s c ⊞₂ ((p + 1) * t) • n' =
      (lift_to_probabilistic_independence_bounds z).proj_map_x j s c := by
  obtain ⟨e₁, e₂, embed_extended_into_augmented⟩ := eval_sum_decomposition_one_point_action_gl_transform j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction K p) (m • n)).proj_map_x j s c = m • n := by
    rw [martingale_type_via_monotone_linear_growth.proj_map_of_embedded, projection_fixes_agreement_point c (c.weight_inverse_exists.mirror_smul_x h₁ m)]
  have hip : fin_sum_inclusion ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) ((martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction K p) (m • n)).proj_map_x j s c) =
      fin_sum_inclusion (lift_to_probabilistic_independence_bounds z) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (m • n)) := by
    rw [hc, martingale_type_via_monotone_linear_growth.principal_smul_compat, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, e₁, e₂]
  have h := step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c) (transfer_structure_embedding_tower_proportionality.val_of_eq_val j s c) (transfer_structure_embedding_tower_proportionality.val_preserving_map_top_eq_top j s c) _ _ hip
  change martingale_type_via_monotone_linear_growth.proj_map_x _ j s c = martingale_type_via_monotone_linear_growth.proj_map_x _ j s c ⊞₂ martingale_type_via_monotone_linear_growth.proj_map_x _ j s c at h
  rw [aggregation_add_smul z hn hk t, h, hc]
  exact (hn.smul m).between_add_n_identity (hn.mirror_smul_pair ((hn.witness_equivalence_under_condition).2 embed_extended_into_augmented) m)

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
