module
public import Proofs.weighted_sum_embedding
import Proofs.lattice_step_functions

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => chain_threshold_structure.main_conclusion_under_induction K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K)

private theorem partial_sum_expansion (f : ℕ) : approx_with_base_radius Λ nd y s f =
    ((Λ).Q f)⁻¹ • weighted_sum_eval_embedding_weighted_sum_approximation (nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).factorization_exponent_stability_result f s) := rfl

private theorem limit_determines_value {x : filtration_structure_filtration_weight_decomposition M} (h : Tendsto (approx_with_base_radius Λ nd y s) atTop (𝓝 x)) : limit_of_approximation p nd y s = x :=
  tendsto_nhds_unique (approx_map_tendsto_limit p nd y s) h

theorem finite_support_truncation {R : ℕ} (h : ∀ v, is_step_function_matrix_step_filtration_foundations (y v) R) : limit_of_approximation p nd y s = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [chain_threshold_structure.Q]
  have hr : ∀ t, (Λ).factorization_exponent_stability_result 0 t = t := fun t => by simp [chain_threshold_structure.factorization_exponent_stability_result]
  rw [limit_map_eq_approx nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [product_sum_eval, hQ, hr, inv_one, one_smul, show nd.trans (embedding_embedding_weighted_sum_approximation Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem embedding_invariance_of_infinite_sum {bilinear_form_nondegenerate_on_S : Fin k' ↪ OnePoint K} {y' : Fin k' → filtration_structure_filtration_weight_decomposition M} (e : Fin k ↪ Fin k') (hn : ∀ v, bilinear_form_nondegenerate_on_S (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : limit_of_approximation p bilinear_form_nondegenerate_on_S y' s = limit_of_approximation p nd y s := by
  refine limit_determines_value p bilinear_form_nondegenerate_on_S y' s ((approx_map_tendsto_limit p nd y s).congr fun f => ?_)
  rw [partial_sum_expansion, partial_sum_expansion, sum_invariant_under_embedding (nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem norm_triangle_inequality_for_infinite_sum (u : filtration_structure_filtration_weight_decomposition M) : ∑ v, fin_sum_inclusion (y v) u ≤ fin_sum_inclusion (limit_of_approximation p nd y s) u := by
  have hip : ∀ {x : ℕ → filtration_structure_filtration_weight_decomposition M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => fin_sum_inclusion (x f) u) atTop (𝓝 (fin_sum_inclusion x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((normed_smul_metric_space.continuous_inner_product_identities_2 (X := filtration_structure_filtration_weight_decomposition M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (lift_tendsto_identity p (y v)))
    (hip (approx_map_tendsto_limit p nd y s)) fun f => ?_
  simp only [partial_sum_expansion, scaled_ker_projection, inner_smul_left_nnreal, ← Finset.mul_sum]
  gcongr
  exact sum_norm_inequality _ _ _ _ u

theorem component_sum_of_infinite_sum : (limit_of_approximation p nd y s).step_mean = ∑ v, (y v).step_mean := by
  refine tendsto_nhds_unique ((step_function_structure_entropy_decomposition_determinant.norm_on_step_function_is_continuous.tendsto _).comp (approx_map_tendsto_limit p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (step_function_structure_entropy_decomposition_determinant.norm_on_step_function_is_continuous.tendsto _).comp (lift_tendsto_identity p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, partial_sum_expansion, scaled_ker_projection, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, weighted_sum_degree, Finset.mul_sum]

theorem one_point_component_independence (s' : OnePoint K) : (limit_of_approximation p nd y s).measure_m_equals_opaque_constant = (limit_of_approximation p nd y s').measure_m_equals_opaque_constant :=
  step_function_structure_entropy_decomposition_determinant.cdf_equality_from_limits (approx_map_tendsto_limit p nd y s) (approx_map_tendsto_limit p nd y s') fun f a => by
    rw [partial_sum_expansion, partial_sum_expansion, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero (q_ne_zero_embedding_weighted_sum_approximation _ f)), step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero (q_ne_zero_embedding_weighted_sum_approximation _ f)),
      sum_step_val_independent_of_point]

theorem monotonicity_of_infinite_sum (h : ∀ v, y v ≤ y' v) : limit_of_approximation p nd y s ≤ limit_of_approximation p nd y' s :=
  step_function_structure_entropy_decomposition_determinant.le_relation_closed.mem_of_tendsto ((approx_map_tendsto_limit p nd y s).prodMk_nhds (approx_map_tendsto_limit p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, partial_sum_expansion]
      exact step_function_structure_entropy_decomposition_determinant.smul_monotone_2 _ (sum_monotone_in_y _ _ _ _ _ fun v => step_function_structure_entropy_decomposition_determinant.smul_monotone_2 _ (h v))

omit [Infinite K] in
private theorem truncation_idempotent_embedding_weighted_sum_approximation {x : filtration_structure_filtration_weight_decomposition M} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) (hR : R ≤ R') : trunc_id_of_bounded R' x = x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem shift_preserves_support_bound {x : filtration_structure_filtration_weight_decomposition M} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    is_step_function_matrix_step_filtration_foundations (x.translate_step q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem scaled_infinite_sum_commutation {f R : ℕ} {w : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) (q : Fin k → ℤ) :
    limit_of_approximation p nd (fun v => (w v).translate_step (q v / (Λ).Q f)) s = (limit_of_approximation p nd w s).translate_step (∑ v, q v / (Λ).Q f) := by
  have hQ := q_ne_zero_embedding_weighted_sum_approximation Λ f
  have sh : ∀ v, (Λ).Q f • (w v).translate_step (q v / (Λ).Q f) = ((Λ).Q f • w v).translate_step (q v) := fun v => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_eval_commute hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, is_step_function_matrix_step_filtration_foundations ((Λ).Q f • (w v).translate_step (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact shift_preserves_support_bound (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := sum_shift_by_integer_powers (nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).translate_step (q v / (Λ).Q f)) R _ ((Λ).factorization_exponent_stability_result f s) q fun v => by
      rw [truncation_idempotent_embedding_weighted_sum_approximation (h v) le_rfl, truncation_idempotent_embedding_weighted_sum_approximation (hl v) le_rfl, sh]
  rw [limit_map_eq_approx nd s h, limit_map_eq_approx nd s (w := fun v => (w v).translate_step _) hl, product_sum_eval, product_sum_eval, key,
    step_function_structure_entropy_decomposition_determinant.smul_eval_commute (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem floor_ratio_limit (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem sum_additivity_of_product (c : Fin k → ℝ) :
    limit_of_approximation p nd (fun v => (y v).translate_step (c v)) s = (limit_of_approximation p nd y s).translate_step (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (floor_ratio_limit (c v)).comp (Q_tendsto_atTop p)
  refine tendsto_nhds_unique (limit_map_continuous p nd s fun v => step_function_structure_entropy_decomposition_determinant.eval_continuous_orthogonal_pair_lattice_steps (lift_tendsto_identity p (y v)) (hc v)) ?_
  refine (step_function_structure_entropy_decomposition_determinant.eval_continuous_orthogonal_pair_lattice_steps (limit_map_continuous p nd s fun v => lift_tendsto_identity p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (scaled_infinite_sum_commutation p nd s (approx_exists_embedding_weighted_sum_approximation _ f y) _).symm

theorem product_of_two_elements (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → filtration_structure_filtration_weight_decomposition M) : limit_of_approximation p nd y s = y 0 ⊞₂ y 1 :=
  limit_determines_value p nd y s <| ((op_continuous.tendsto _).comp
    ((lift_tendsto_identity p (y 0)).prodMk_nhds (lift_tendsto_identity p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, partial_sum_expansion, sum_of_two_equals_binary_op, box_equivariant, scaled_ker_projection]

theorem product_of_one_element (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → filtration_structure_filtration_weight_decomposition M) : limit_of_approximation p nd y s = y 0 :=
  limit_determines_value p nd y s <| (lift_tendsto_identity p (y 0)).congr fun f => by rw [partial_sum_expansion, sum_of_one_equals_single_term]; rfl

theorem product_of_empty (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → filtration_structure_filtration_weight_decomposition M) : limit_of_approximation p nd y s = 0 :=
  limit_determines_value p nd y s <| tendsto_const_nhds.congr fun f => by rw [partial_sum_expansion, sum_of_zero_equals_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]

theorem product_commutes_with_scalar_action {f R : ℕ} {w : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) (e : ℕ) :
    limit_of_approximation p (nd.trans (embedding_embedding_weighted_sum_approximation Λ e)) (fun v => (Λ).Q e • w v) ((Λ).factorization_exponent_stability_result e s) = (Λ).Q e • limit_of_approximation p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, Q_add_mul, mul_comm]
  have hnd : (nd.trans (embedding_embedding_weighted_sum_approximation Λ e)).trans (embedding_embedding_weighted_sum_approximation Λ f) = nd.trans (embedding_embedding_weighted_sum_approximation Λ (f + e)) :=
    Function.Embedding.ext fun v => (add_compose _ f e _).symm
  rw [limit_map_eq_approx _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, limit_map_eq_approx nd s h,
    ← lift_invariant nd s h e]
  simp only [product_sum_eval, hQ, hnd, ← add_compose, smul_smul, Q_add_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (q_ne_zero_embedding_weighted_sum_approximation _ e), one_mul]

theorem product_commutes_with_scalar_action_simple (e : ℕ) :
    limit_of_approximation p (nd.trans (embedding_embedding_weighted_sum_approximation Λ e)) (fun v => (Λ).Q e • y v) ((Λ).factorization_exponent_stability_result e s) = (Λ).Q e • limit_of_approximation p nd y s := by
  have hs : ∀ {x : ℕ → filtration_structure_filtration_weight_decomposition M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (limit_map_continuous p _ _ fun v => hs (lift_tendsto_identity p (y v))) ?_
  exact (hs (limit_map_continuous p nd s fun v => lift_tendsto_identity p (y v))).congr fun f =>
    (product_commutes_with_scalar_action p nd s (approx_exists_embedding_weighted_sum_approximation _ f y) e).symm

omit [Infinite K] in
theorem frobenius_map_formula (f : ℕ) : (Λ).factorization_exponent_stability_result f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem product_invariant_under_GL2 [DecidableEq K] (γ : GL (Fin 2) K) {bilinear_form_nondegenerate_on_S : Fin k ↪ OnePoint K} (h : ∀ v, bilinear_form_nondegenerate_on_S v = γ • nd v) :
    limit_of_approximation p bilinear_form_nondegenerate_on_S y (γ • s) = limit_of_approximation p nd y s := by
  have hr : ∀ f t, (Λ).factorization_exponent_stability_result f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).factorization_exponent_stability_result f t := fun f t => by
    rw [frobenius_map_formula, OnePoint.map_smul]
  refine limit_determines_value p bilinear_form_nondegenerate_on_S y (γ • s) ((approx_map_tendsto_limit p nd y s).congr fun f => ?_)
  rw [partial_sum_expansion, partial_sum_expansion, hr, sum_invariant_under_gl2_action (nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) _ _ _ _ (bilinear_form_nondegenerate_on_S := bilinear_form_nondegenerate_on_S.trans (embedding_embedding_weighted_sum_approximation Λ f)) fun v => by
    change (Λ).factorization_exponent_stability_result f (bilinear_form_nondegenerate_on_S v) = _ • (Λ).factorization_exponent_stability_result f (nd v); rw [h, hr]]

theorem product_commutes_with_module_homomorphism {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    limit_of_approximation p nd (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y v)) s = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (limit_of_approximation p nd y s) :=
  limit_determines_value p nd _ s <| ((finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ hφ).continuous.tendsto _ |>.comp (approx_map_tendsto_limit p nd y s)).congr
    fun f => by simp only [Function.comp_apply, partial_sum_expansion, finite_strict_complete_distance.map_preserves_smul, ← sum_commutes_with_homomorphism]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
