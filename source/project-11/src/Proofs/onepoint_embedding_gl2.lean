module

public import Proofs.gauss_sum_one_point_action_2
public import Proofs.jordan_block_gauss_sum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K}
namespace one_point_action_gl_transform

section indexing_map_density_and_fiber_bounds
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem three_point_set_card : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem sum_const_onePoint_zmod_p (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, three_point_set_card, nsmul_eq_mul]; push_cast; rfl
theorem finSum_toOnePoint_eval (z : OnePoint (ZMod p) → M.F) (s) : lift_along_embedding p z (onepoint_embedding_zmodp_to_k (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective s)
theorem sum_reindexing_one_point {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ one_point_embedding_finset p K, F v = ∑ s, F (onepoint_embedding_zmodp_to_k p s) := Finset.sum_map _ _ _
theorem prop_holds_on_embedded_onePoint {P : OnePoint K → Prop} (h : ∀ s, P (onepoint_embedding_zmodp_to_k p s)) : ∀ v ∈ one_point_embedding_finset p K, P v := fun v boolean_component_weight => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  exact h s
theorem ring_hom_preserves_zero_in_zmod : onepoint_embedding_zmodp_to_k p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [onepoint_embedding_zmodp_to_k]
theorem ring_hom_preserves_infinity : onepoint_embedding_zmodp_to_k p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem embedding_commutes_with_GL2_action [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    onepoint_embedding_zmodp_to_k (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • onepoint_embedding_zmodp_to_k (K := K) p s := OnePoint.map_smul _ γ s
end indexing_map_density_and_fiber_bounds

variable (z z' : OnePoint (ZMod p) → M.F)
theorem z_eq_finSum_composition : lift_to_probabilistic_independence_bounds z = limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_along_embedding p z) := rfl
theorem product_eval_eq_lift (t : OnePoint K) : (lift_to_probabilistic_independence_bounds z).support_pair t = evaluate_at_infty z t := eval_at_point_probabilistic_independence_bounds ..
theorem product_map_compatibility_one_point_action_gl_transform : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure (one_point_embedding_finset p K) (lift_along_embedding p z) (lift_to_probabilistic_independence_bounds z) := satisfies_admissibility ..
theorem product_norm_eq : norm_from_origin (lift_to_probabilistic_independence_bounds z) = norm_at_infty z := invariant_under_point ..
theorem product_dual_action_formula (ξ : linear_recurrence_and_polynomial_bounds p M) :
    transcendental_extension_transcendental_valuation_approximation_2.polynomial_dominates (one_point_embedding_finset p K) (lift_along_embedding p z) ξ = ∑ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (z s) ξ - ξ.sup_value := by
  simp only [transcendental_extension_transcendental_valuation_approximation_2.polynomial_dominates, sum_reindexing_one_point, finSum_toOnePoint_eval]
theorem product_dist_bound_one_point_action_gl_transform : dist (lift_to_probabilistic_independence_bounds z) (lift_to_probabilistic_independence_bounds z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_reindexing_one_point, finSum_toOnePoint_eval] using (product_map_compatibility_one_point_action_gl_transform z).tree_dist_le_step_dist (product_map_compatibility_one_point_action_gl_transform z')
theorem product_norm_subadditive : norm_at_infty z ≤ ∑ s, norm_from_origin (z s) := by
  simpa only [sum_reindexing_one_point, finSum_toOnePoint_eval] using! norm_agg_le_sum_norm p (one_point_embedding_finset p K) (lift_along_embedding p z) OnePoint.infty
theorem product_norm_lipschitz : norm_at_infty z ≤ norm_at_infty z' + ∑ s, dist (z s) (z' s) := by
  rw [← product_norm_eq, ← product_norm_eq]
  unfold norm_from_origin
  linarith [product_dist_bound_one_point_action_gl_transform z z', dist_triangle (lift_to_probabilistic_independence_bounds z) (lift_to_probabilistic_independence_bounds z') 0]
theorem lift_component_sum (t : OnePoint K) : (evaluate_at_infty z t).step_mean = ∑ s, (z s).step_mean := by
  simpa only [sum_reindexing_one_point, finSum_toOnePoint_eval] using! agg_component_eq_sum p (one_point_embedding_finset p K) (lift_along_embedding p z) t
theorem product_pairing_inequality (y : M.F) : ∑ s, inner_product_form (z s) y ≤ inner_product_form (lift_to_probabilistic_independence_bounds z) (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ y) := by
  have fin : (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (chain_threshold_structure.iterated_frobenius K p) y).martingale_integrable := by rw [transcendental_extension_transcendental_valuation_approximation_2.martingale_integrable, transcendental_extension_transcendental_valuation_approximation_2.lift_vanishing_invariant]; exact ENNReal.zero_ne_top
  simpa only [transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_eval_on_basis, sum_reindexing_one_point, finSum_toOnePoint_eval, dist_symm_normed_cone_structure (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ y)] using (product_map_compatibility_one_point_action_gl_transform z).le _ fin
theorem product_commutes_with_hom (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    lift_to_probabilistic_independence_bounds (fun s => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z s)) = (lift_to_probabilistic_independence_bounds z).hom φ hφ := functoriality_under_hom p (one_point_embedding_finset p K) (lift_along_embedding p z) φ hφ
theorem product_gl_equivariance [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    lift_to_probabilistic_independence_bounds (fun s => z (γ • s)) = (lift_to_probabilistic_independence_bounds z).F_gl_action_compat (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (one_point_embedding_finset p K).image (γ' • ·) = one_point_embedding_finset p K := by
    refine Finset.eq_of_subset_of_card_le (fun v boolean_component_weight => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 boolean_component_weight
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, embedding_commutes_with_GL2_action γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun t => ?_
  rw [transcendental_extension_transcendental_valuation_approximation_2.gl_action_on_point, z_eq_finSum_composition, z_eq_finSum_composition, eval_at_point_probabilistic_independence_bounds, eval_at_point_probabilistic_independence_bounds, ← agg_gl_invariant p _ _ t γ', image]
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ (prop_holds_on_embedded_onePoint fun s => ?_)
  have : γ'⁻¹ • onepoint_embedding_zmodp_to_k (K := K) p s = onepoint_embedding_zmodp_to_k p (γ⁻¹ • s) := by rw [embedding_commutes_with_GL2_action, map_inv]
  rw [this, finSum_toOnePoint_eval, finSum_toOnePoint_eval, smul_inv_smul]
theorem product_add_smul_shift {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z s)) (t : ℝ≥0) :
    lift_to_probabilistic_independence_bounds (fun s => z s ⊞₂ t • n) = lift_to_probabilistic_independence_bounds z ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (((p + 1) * t) • n) := by
  have := additive_shift_formula p (one_point_embedding_finset p K) (lift_along_embedding p z) hn (prop_holds_on_embedded_onePoint fun s => by rw [finSum_toOnePoint_eval]; exact hk s) fun _ => t
  rw [sum_reindexing_one_point, Finset.sum_const, Finset.card_univ, three_point_set_card, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem lift_add_smul_shift {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    evaluate_at_infty (fun s => z s ⊞₂ t • n) v = evaluate_at_infty z v ⊞₂ ((p + 1) * t) • n := by
  have := shift_linearity_of_construction p (one_point_embedding_finset p K) (lift_along_embedding p z) v hn (prop_holds_on_embedded_onePoint fun s => by rw [finSum_toOnePoint_eval]; exact hk s) fun _ => t
  rw [sum_reindexing_one_point, Finset.sum_const, Finset.card_univ, three_point_set_card, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem invariant_under_GL2 (γ : GL (Fin 2) (ZMod p)) : norm_at_infty (fun s => z (γ • s)) = norm_at_infty z := by
  classical
  have h := ((lift_to_probabilistic_independence_bounds z).gl_action_invariance_martingale_evaluation_projection_properties_2 (lift_to_probabilistic_independence_bounds z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [inner_self_eq_norm_sq_normed_cone_structure_2, inner_self_eq_norm_sq_normed_cone_structure_2, ← product_gl_equivariance, product_norm_eq, product_norm_eq] at h
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 h
theorem norm_hom_invariant (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    norm_at_infty (fun s => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z s)) = norm_at_infty z := by
  rw [norm_at_infty, ← product_eval_eq_lift, product_commutes_with_hom, transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, isometry_preserves_norm_probabilistic_independence_bounds_2, product_eval_eq_lift, norm_at_infty]

omit [Infinite K] in
theorem stabilizer_fixes_point (c : pair_with_step_bound M) {y : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' y) : c.map_gen_x.to_module_map y = y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun t => c.comap_unit_eq_self (h t))
omit [Infinite K] in
theorem exists_transfer_cohomology_class (c : pair_with_step_bound M) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    ∃ c' : pair_with_step_bound N, c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z ∧ c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (isometry_preserves_relation_iff φ hφ).2 c.H_dominates_image, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem transfer_commutes_with_action (c : pair_with_step_bound M) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') (y : M.F) :
    finite_strict_complete_distance.cone_maps_to_cone φ hφ (c.map_gen_x.to_module_map y) = c'.map_gen_x.to_module_map (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) := by
  have card_le_pow_self : (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (chain_threshold_structure.one_2 K) y).hom φ hφ = transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) :=
    transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => by rw [transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift]
  rw [← transcendental_extension_transcendental_valuation_approximation_2.proj_map_of_embedded (Λ := chain_threshold_structure.one_2 K) 0 OnePoint.infty c, ← transcendental_extension_transcendental_valuation_approximation_2.proj_map_of_embedded (Λ := chain_threshold_structure.one_2 K) 0 OnePoint.infty c',
    ← card_le_pow_self, transcendental_extension_transcendental_valuation_approximation_2.basis_hom_map_commutes _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M)
theorem cocycle_gl_action_equivariance (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (lift_to_probabilistic_independence_bounds fun s => z (γ • s)).proj_map_x j (onepoint_embedding_zmodp_to_k p u) c = (lift_to_probabilistic_independence_bounds z).proj_map_x j (onepoint_embedding_zmodp_to_k p (γ • u)) c := by
  classical
  rw [product_gl_equivariance, transcendental_extension_transcendental_valuation_approximation_2.gl_equivariance, embedding_commutes_with_GL2_action]
theorem transfer_cocycle_compatibility (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
    (c' : pair_with_step_bound N) (hz : c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') :
    finite_strict_complete_distance.cone_maps_to_cone φ hφ ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) = (lift_to_probabilistic_independence_bounds fun s => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z s)).proj_map_x j s c' := by
  rw [product_commutes_with_hom, transcendental_extension_transcendental_valuation_approximation_2.basis_hom_map_commutes _ _ _ c φ hφ c' hz hz']
theorem cocycle_value_at_infinity : ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c).C_measure_equals = (evaluate_at_infty z OnePoint.infty).C_measure_equals := by
  rw [transcendental_extension_transcendental_valuation_approximation_2.proj_map_norm_preserved, ← product_eval_eq_lift, transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_2]
theorem cocycle_degree_formula : norm_from_origin ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) = norm_at_infty z := by rw [transcendental_extension_transcendental_valuation_approximation_2.proj_map_val_preserved, product_norm_eq]
variable {c}
omit [Algebra (ZMod p) K] in
theorem cocycle_norm_lower_bound (ξ : linear_recurrence_and_polynomial_bounds p M) {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' y) :
    inner_product_form ξ (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ y) ≤ inner_product_form (ξ.proj_map_x j s c) y := by
  have := ξ.proj_map_distance_nonexpanding (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ y) j s c
  rwa [transcendental_extension_transcendental_valuation_approximation_2.proj_map_of_embedded, stabilizer_fixes_point c hy] at this
theorem cocycle_norm_sum_bound {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' y) : ∑ s, inner_product_form (z s) y ≤ inner_product_form ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) y :=
  (product_pairing_inequality z y).trans (cocycle_norm_lower_bound j s _ hy)
variable {z} {n n' : M.F}
theorem cocycle_norm_exact_on_congruent (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z s)) (h₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' n)
    (h₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' n') : inner_product_form ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) n = ∑ s, inner_product_form (z s) n ∧
      inner_product_form (lift_to_probabilistic_independence_bounds z) (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ n) = ∑ s, inner_product_form (z s) n ∧ sieve_parameter_conditions n n' ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) := by
  have sum : ∑ s, inner_product_form (z s) n + ∑ s, inner_product_form (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.step_decomposition_iff _).1 (hk s)
  have := hn.mirror_inner_product_nonpos ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c)
  have := product_pairing_inequality z n
  have := cocycle_norm_lower_bound j s (lift_to_probabilistic_independence_bounds z) h₁
  have := cocycle_norm_sum_bound z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [sieve_parameter_conditions]; linarith
theorem cocycle_shift_identity (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ s, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z s)) (h₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' n)
    (h₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' n') (t : ℝ≥0) :
    (lift_to_probabilistic_independence_bounds fun s => z s ⊞₂ t • n).proj_map_x j s c ⊞₂ ((p + 1) * t) • n' = (lift_to_probabilistic_independence_bounds z).proj_map_x j s c := by
  obtain ⟨e₁, e₂, par⟩ := cocycle_norm_exact_on_congruent j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have eval_with_bound : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' (r • n) := (c.H_dominates_image.step_decomposition_iff _).2 (sieve_parameter_conditions.smul ((c.H_dominates_image.step_decomposition_iff _).1 h₁) r)
  have card_le_pow_self : (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (chain_threshold_structure.iterated_frobenius K p) (r • n)).proj_map_x j s c = r • n := by rw [transcendental_extension_transcendental_valuation_approximation_2.proj_map_of_embedded, stabilizer_fixes_point c eval_with_bound]
  have box : transcendental_extension_transcendental_valuation_approximation_2.proj_map_x (lift_to_probabilistic_independence_bounds z ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (r • n)) j s c =
      (lift_to_probabilistic_independence_bounds z).proj_map_x j s c ⊞₂ (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (chain_threshold_structure.iterated_frobenius K p) (r • n)).proj_map_x j s c := by
    refine step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ _ _ ?_
    change inner_product_form ((lift_to_probabilistic_independence_bounds z).proj_map_x j s c) ((transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (chain_threshold_structure.iterated_frobenius K p) (r • n)).proj_map_x j s c) = _
    rw [card_le_pow_self, transcendental_extension_transcendental_valuation_approximation_2.lift_commutes_with_smul, bregman_smul_right, bregman_smul_right, e₁, e₂]
  rw [product_add_smul_shift z hn hk, box, card_le_pow_self]
  exact sieve_parameter_conditions.relation_descend (dist_zero_scalar_mul hn r) (par.subrelation_scalar_mult r)

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
