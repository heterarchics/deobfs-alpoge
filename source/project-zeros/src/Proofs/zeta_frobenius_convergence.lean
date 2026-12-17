module
public import Proofs.frobenius_twist_construction
import Proofs.finset_embedding_enumeration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations embedding_weighted_sum_approximation
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
theorem weighted_sum_via_enumeration {k : ℕ} (D : matrix_step_function_data_structure M k) (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.integral_step_def v (def_height_bounds_and_constructions_3 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : evaluate_at_onepoint N z R s = D.mk_step_function_data.support_pair (def_height_bounds_and_constructions_3 s) := by
  exact (finset_is_range_of_embedding.weighted_sum_via_enumeration (nd := ⟨nd, nd_injective D hg⟩) hN z s R).trans
    (diagram_sum_eval_eq _ (fun v => z (nd v)) R s D hg fun v => by rw [← hz v, ((D.int v).mono (hR v)).trunc_id_of_bounded]).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)
private theorem zeta_via_frobenius_lift : limit_of_frobenius_twists p N z s = limit_of_approximation p (canonical_embedding_of_finset N) (fun v => z (canonical_embedding_of_finset N v)) s := (enumeration_exists_embedding_weighted_sum_approximation N).tower_sum_decomposition z s p
omit [Infinite K] in
theorem frobenius_lift_fixed_point [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    tensor_decomposition_full p e (onepoint_embedding_zmodp_to_k (K := K) p v) = onepoint_embedding_zmodp_to_k p v ∧ (chain_threshold_structure.up_one_order_equiv K p).up e (onepoint_embedding_zmodp_to_k (K := K) p v) = onepoint_embedding_zmodp_to_k p v := by
  have up : (chain_threshold_structure.up_one_order_equiv K p).up e (onepoint_embedding_zmodp_to_k (K := K) p v) = onepoint_embedding_zmodp_to_k p v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg some <| Function.iterate_fixed (f := ⇑(frobeniusEquiv K p))
        (by rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ZMod.pow_card]) e
  exact ⟨(congrArg (tensor_decomposition_full p e) up).symm.trans (chain_threshold_structure.down_then_up_is_id ..), up⟩
theorem zeta_converges_to_limit : Tendsto (frobenius_twist_evaluation (chain_threshold_structure.up_one_order_equiv K p) N z s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) := by
  rw [(enumeration_exists_embedding_weighted_sum_approximation N).lattice_sum_via_enumeration, zeta_via_frobenius_lift]; exact approx_map_tendsto_limit p ..
theorem zeta_equals_partial_zeta_bounded {R : ℕ} (hz : ∀ v ∈ N, is_step_function_matrix_step_filtration_foundations (z v) R) : limit_of_frobenius_twists p N z s = evaluate_at_onepoint N z R s := by
  rw [zeta_via_frobenius_lift, (enumeration_exists_embedding_weighted_sum_approximation N).weighted_sum_via_enumeration]
  exact finite_support_truncation p _ _ s fun i => hz _ ((enumeration_exists_embedding_weighted_sum_approximation N).above_mem_C i)
theorem zeta_equals_divisor_eval_general {k : ℕ} (D : matrix_step_function_data_structure M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.integral_step_def v (def_height_bounds_and_constructions_3 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : limit_of_frobenius_twists p N z s = D.mk_step_function_data.support_pair (def_height_bounds_and_constructions_3 s) := by
  have hR : ∀ v, D.R v ≤ D.total_rank_sum := fun v => Finset.single_le_sum (by simp) (by simp)
  refine (zeta_equals_partial_zeta_bounded p N z s fun v boolean_component_weight => ?_).trans (weighted_sum_via_enumeration D N z _ nd hN hg hz hR s)
  obtain ⟨i, rfl⟩ := (hN v).1 boolean_component_weight
  exact hz i ▸ (D.int i).mono (hR i)
theorem sum_congr_probabilistic_independence_bounds (h : ∀ v ∈ N, z v = z' v) : limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N z' s := by
  simp only [zeta_via_frobenius_lift, h _ ((enumeration_exists_embedding_weighted_sum_approximation N).above_mem_C _)]
theorem sum_subset_zero_ext {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    limit_of_frobenius_twists p N' z s = limit_of_frobenius_twists p N z s := by
  obtain ⟨e, hn, out⟩ := (enumeration_exists_embedding_weighted_sum_approximation N).bundle_T_nonzero_surjective (enumeration_exists_embedding_weighted_sum_approximation N') h
  rw [(enumeration_exists_embedding_weighted_sum_approximation N').tower_sum_decomposition z s p, zeta_via_frobenius_lift]
  exact embedding_invariance_of_infinite_sum p _ _ s e hn (by simp [hn]) fun w hw => h0 _ ((enumeration_exists_embedding_weighted_sum_approximation N').above_mem_C w) (out w hw)
theorem sum_dist_le_sum_dist : dist (limit_of_frobenius_twists p N z s) (limit_of_frobenius_twists p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [zeta_via_frobenius_lift, zeta_via_frobenius_lift, (enumeration_exists_embedding_weighted_sum_approximation N).sum_over_enumeration]; exact limit_map_lipschitz p ..
theorem sum_zero_probabilistic_independence_bounds : limit_of_frobenius_twists p N (fun _ => (0 : weight_support_and_adic_conditions M)) s = 0 := by
  rw [sum_subset_zero_ext p _ s (Finset.empty_subset N) fun _ _ _ => rfl, zeta_via_frobenius_lift]
  exact product_of_empty p ..
theorem norm_sum_le_sum_norm_probabilistic_independence_bounds : norm_from_origin (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, norm_from_origin (z v) := by
  simpa only [norm_from_origin, sum_zero_probabilistic_independence_bounds] using sum_dist_le_sum_dist p N z (fun _ => 0) s
theorem sum_seminorm_le_seminorm_sum (u : weight_support_and_adic_conditions M) : ∑ v ∈ N, inner_product_form (z v) u ≤ inner_product_form (limit_of_frobenius_twists p N z s) u := by
  rw [zeta_via_frobenius_lift, (enumeration_exists_embedding_weighted_sum_approximation N).sum_over_enumeration]; exact norm_triangle_inequality_for_infinite_sum p _ _ s u
theorem sum_component : (limit_of_frobenius_twists p N z s).step_mean = ∑ v ∈ N, (z v).step_mean := by
  rw [zeta_via_frobenius_lift, (enumeration_exists_embedding_weighted_sum_approximation N).sum_over_enumeration]; exact component_sum_of_infinite_sum p ..
theorem sum_independent_of_basepoint (s' : OnePoint K) : (limit_of_frobenius_twists p N z s).pushforward_measure = (limit_of_frobenius_twists p N z s').pushforward_measure := by
  rw [zeta_via_frobenius_lift, zeta_via_frobenius_lift]; exact one_point_component_independence p _ _ s s'
theorem norm_independent_of_basepoint_probabilistic_independence_bounds_3 (s' : OnePoint K) : norm_from_origin (limit_of_frobenius_twists p N z s) = norm_from_origin (limit_of_frobenius_twists p N z s') := by
  have h := congrArg (fun μ : Measure ℝ => ∫ a, a ^ 2 ∂μ) (sum_independent_of_basepoint p N z s s')
  simp only [← step_function_structure_entropy_decomposition_determinant.second_moment_as_integral] at h
  exact (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 h
theorem sum_step_monotone (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (limit_of_frobenius_twists p N z s).step a ≤ (limit_of_frobenius_twists p N z' s).step a := by
  rw [zeta_via_frobenius_lift, zeta_via_frobenius_lift]
  exact monotonicity_of_infinite_sum p _ _ _ s (fun i => h _ ((enumeration_exists_embedding_weighted_sum_approximation N).above_mem_C i)) a
theorem sum_linear_map (c : OnePoint K → ℝ) :
    limit_of_frobenius_twists p N (fun v => (z v).translate_step (c v)) s = (limit_of_frobenius_twists p N z s).translate_step (∑ v ∈ N, c v) := by
  rw [zeta_via_frobenius_lift, zeta_via_frobenius_lift, (enumeration_exists_embedding_weighted_sum_approximation N).sum_over_enumeration]; exact sum_additivity_of_product p _ _ s _
theorem sum_pair_2 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : limit_of_frobenius_twists p {a, b} z s = z a ⊞₂ z b := by
  let nd : Fin 2 ↪ OnePoint K := ⟨![a, b], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hr : finset_is_range_of_embedding nd {a, b} := fun v => by simp [nd, Fin.exists_fin_two, @eq_comm _ v]; rfl
  rw [hr.tower_sum_decomposition]; exact product_of_two_elements p ..
theorem sum_singleton_2 (a : OnePoint K) : limit_of_frobenius_twists p {a} z s = z a := by
  have hr : finset_is_range_of_embedding (⟨fun _ => a, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ OnePoint K) {a} := fun v => by
    simp [@eq_comm _ v]; rfl
  rw [hr.tower_sum_decomposition]; exact product_of_one_element p ..
theorem sum_scaling [DecidableEq (OnePoint K)] (e : ℕ) :
    limit_of_frobenius_twists p (N.image (tensor_decomposition_full p e)) (fun v => (p : ℝ≥0) ^ e • z ((chain_threshold_structure.up_one_order_equiv K p).up e v)) (tensor_decomposition_full p e s) =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p N z s := by
  have hr : finset_is_range_of_embedding ((canonical_embedding_of_finset N).trans (embedding_embedding_weighted_sum_approximation (chain_threshold_structure.up_one_order_equiv K p) e)) (N.image (tensor_decomposition_full p e)) := (enumeration_exists_embedding_weighted_sum_approximation N).scaled_approximating_set _
  rw [hr.tower_sum_decomposition, zeta_via_frobenius_lift]
  simpa only [Function.Embedding.trans_apply, embedding_embedding_weighted_sum_approximation, Function.Embedding.coeFn_mk, chain_threshold_structure.up_then_down_is_id, Q_eq_p_pow] using
    product_commutes_with_scalar_action_simple p (canonical_embedding_of_finset N) (fun i => z (canonical_embedding_of_finset N i)) s e
theorem sum_scaling_zmod [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => (p : ℝ≥0) ^ e • z v) (tensor_decomposition_full p e s) =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z s := by
  classical
  have hC : (C.map (onepoint_embedding_zmodp_to_k p)).image (tensor_decomposition_full p e) = C.map (onepoint_embedding_zmodp_to_k (K := K) p) := by ext w; simp [frobenius_lift_fixed_point]
  rw [← sum_scaling, hC]
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [(frobenius_lift_fixed_point p e u).2]
theorem sum_gl_invariant [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    limit_of_frobenius_twists p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = limit_of_frobenius_twists p N z s := by
  have hr : finset_is_range_of_embedding ((canonical_embedding_of_finset N).trans ⟨_, MulAction.injective γ⟩) (N.image (γ • ·)) := (enumeration_exists_embedding_weighted_sum_approximation N).scaled_approximating_set _
  rw [hr.tower_sum_decomposition, zeta_via_frobenius_lift]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, inv_smul_smul]
  exact product_invariant_under_GL2 p _ _ s γ fun _ => rfl
theorem commorphism_preserves_weighted_sum {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := M') (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) :
    limit_of_frobenius_twists p N (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z v)) s = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (limit_of_frobenius_twists p N z s) := by
  rw [zeta_via_frobenius_lift, zeta_via_frobenius_lift]; exact product_commutes_with_module_homomorphism p _ _ s φ hφ
end entropy_decomposition_determinant.probabilistic_independence_bounds
