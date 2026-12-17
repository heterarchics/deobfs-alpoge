module

public import Proofs.frobenius_twist_construction
import Proofs.finset_embedding_reindex

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations embedding_weighted_sum_approximation
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
theorem eq_of_divisor_data {k : ℕ} (D : matrix_step_function_data_structure M k) (N : Finset (OnePoint K)) (z : OnePoint K → bounded_height_hom_structure M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.linear_map_preserves_reduction v (scaled_y0 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : evaluate_at_onepoint N z R s = D.horner_eval.ef (scaled_y0 s) := by
  rw [finset_is_range_of_embedding.eq_of_divisor_data (nd := ⟨nd, nd_injective_of_val_zero D hg⟩) hN]
  exact (diagram_eval_eq_weighted_sum _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).step_function_truncate.symm.trans (congrArg (step_function_truncate R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → bounded_height_hom_structure M) (s : OnePoint K)
omit [Infinite K] in
theorem frobenius_fixed_point_probabilistic_independence_bounds [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    exists_root_extending_independent_tuple p e (ratio_in_field (K := K) p v) = ratio_in_field p v ∧ (chain_threshold_structure.iterated_frobenius K p).up e (ratio_in_field (K := K) p v) = ratio_in_field p v := by
  have up : (chain_threshold_structure.iterated_frobenius K p).up e (ratio_in_field (K := K) p v) = ratio_in_field p v := by
    cases v with
    | infty => rfl
    | coe a => exact (frobenius_up_power_embedding_weighted_sum_approximation_2 p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, exists_root_extending_independent_tuple, chain_threshold_structure.down_up_id_one_point, up], up⟩
theorem tendsto_partial_sum : Tendsto (frobenius_twist_evaluation (chain_threshold_structure.iterated_frobenius K p) N z s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) := by
  rw [(canonical_embedding_covers_finset N).measure_reindexing_via_embedding, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q]
  exact approximation_converges_to_limit ..
theorem eq_of_bounded_valuation {R : ℕ} (hz : ∀ v ∈ N, is_step_function_matrix_step_filtration_foundations (z v) R) : limit_of_frobenius_twists p N z s = evaluate_at_onepoint N z R s := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).eq_of_divisor_data]
  exact eq_under_rank_condition _ _ _ _ fun v => hz _ ((canonical_embedding_covers_finset N).mem_2 v)
theorem eq_of_divisor_data_no_bound {k : ℕ} (D : matrix_step_function_data_structure M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.linear_map_preserves_reduction v (scaled_y0 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : limit_of_frobenius_twists p N z s = D.horner_eval.ef (scaled_y0 s) := by
  have hR : ∀ v, D.R v ≤ D.is_real_vector := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [eq_of_bounded_valuation p N z s (R := D.is_real_vector) fun v ratio_le_sum_cross => ?_, eq_of_divisor_data D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 ratio_le_sum_cross
  exact hz i ▸ (D.int i).mono (hR i)
theorem congr_valuation_probabilistic_independence_bounds (h : ∀ v ∈ N, z v = z' v) : limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N z' s := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q]
  exact congrArg (limit_of_approximation p _ · s) (funext fun v => h _ ((canonical_embedding_covers_finset N).mem_2 v))
theorem extend_finset_zero {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    limit_of_frobenius_twists p N' z s = limit_of_frobenius_twists p N z s := by
  obtain ⟨e, he, off⟩ := (canonical_embedding_covers_finset N).pi_T_nonzero_implies_sigma (canonical_embedding_covers_finset N') h
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N').P_equals_G_nonzero_q]
  exact invariant_under_embedding_extension _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((canonical_embedding_covers_finset N').mem_2 w) (off w hw)
theorem dist_agg_le_sum_dist : dist (limit_of_frobenius_twists p N z s) (limit_of_frobenius_twists p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq]
  exact limit_lipschitz ..
theorem agg_zero_eq_zero : limit_of_frobenius_twists p N (fun _ => (0 : bounded_height_hom_structure M)) s = 0 := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, invariant_under_embedding_extension p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, combined_fin0_eq_zero]
theorem norm_agg_le_sum_norm : hermitian_norm (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, hermitian_norm (z v) := by
  simpa only [agg_zero_eq_zero, hermitian_norm] using dist_agg_le_sum_dist p N z (fun _ => 0) s
theorem sum_eval_le_agg_eval (u : bounded_height_hom_structure M) : ∑ v ∈ N, inner_product_def (z v) u ≤ inner_product_def (limit_of_frobenius_twists p N z s) u := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq]
  exact sum_eval_le_eval_of_sum ..
theorem agg_component_eq_sum : (limit_of_frobenius_twists p N z s).step_mean = ∑ v ∈ N, (z v).step_mean := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq, combined_eq_sum]
theorem agg_component_independent_of_basepoint (s' : OnePoint K) : (limit_of_frobenius_twists p N z s).ad_equiv_t_scalar_action = (limit_of_frobenius_twists p N z s').ad_equiv_t_scalar_action := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q]
  exact combined_independent_of_s ..
theorem norm_independent_of_basepoint_probabilistic_independence_bounds_2 (s' : OnePoint K) : hermitian_norm (limit_of_frobenius_twists p N z s) = hermitian_norm (limit_of_frobenius_twists p N z s') :=
  (sq_eq_sq₀ (sup_det_nonneg _) (sup_det_nonneg _)).1 (by rw [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, agg_component_independent_of_basepoint p N z s s'])
theorem agg_step_monotone (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (limit_of_frobenius_twists p N z s).step a ≤ (limit_of_frobenius_twists p N z' s).step a := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q]
  exact combined_monotone_in_y _ _ _ _ _ (fun v => h _ ((canonical_embedding_covers_finset N).mem_2 v)) a
theorem agg_linear_map (c : OnePoint K → ℝ) :
    limit_of_frobenius_twists p N (fun v => (z v).is_unit_translation (c v)) s = (limit_of_frobenius_twists p N z s).is_unit_translation (∑ v ∈ N, c v) := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq, combined_eval_additive]
theorem agg_pair_eq_binary_op [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : limit_of_frobenius_twists p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [finset_is_range_of_embedding.P_equals_G_nonzero_q (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], combined_fin2_eq_binary_op]
  rfl
theorem agg_singleton_eq_self (a : OnePoint K) : limit_of_frobenius_twists p {a} z s = z a := by
  rw [finset_is_range_of_embedding.P_equals_G_nonzero_q (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    combined_fin1_eq_identity]
  rfl
theorem agg_scaled_by_prime_power [DecidableEq (OnePoint K)] (e : ℕ) :
    limit_of_frobenius_twists p (N.image (exists_root_extending_independent_tuple p e)) (fun v => (p : ℝ≥0) ^ e • z ((chain_threshold_structure.iterated_frobenius K p).up e v)) (exists_root_extending_independent_tuple p e s) =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p N z s := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, finset_is_range_of_embedding.P_equals_G_nonzero_q (N := N.image (exists_root_extending_independent_tuple p e)) ((canonical_embedding_covers_finset N).field_range_embedding (v_embedding _ e)),
    ← q_eq_p_pow (K := K), ← combined_scaling_simplified]
  simp only [Function.Embedding.trans_apply, v_embedding, Function.Embedding.coeFn_mk, chain_threshold_structure.up_down_id_one_point]
theorem agg_scaled_by_prime_power_zmod [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    limit_of_frobenius_twists p (C.map (ratio_in_field p)) (fun v => (p : ℝ≥0) ^ e • z v) (exists_root_extending_independent_tuple p e s) =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (ratio_in_field p)) z s := by
  classical
  have fixed : (C.map (ratio_in_field p)).image (exists_root_extending_independent_tuple p e) = C.map (ratio_in_field (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (frobenius_fixed_point_probabilistic_independence_bounds p e v).1
  rw [← agg_scaled_by_prime_power, fixed]
  refine congr_valuation_probabilistic_independence_bounds _ _ _ _ _ fun v ratio_le_sum_cross => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 ratio_le_sum_cross
  rw [(frobenius_fixed_point_probabilistic_independence_bounds p e c).2]
theorem agg_gl_invariant [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    limit_of_frobenius_twists p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = limit_of_frobenius_twists p N z s := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q,
    finset_is_range_of_embedding.P_equals_G_nonzero_q (N := N.image (γ • ·)) ((canonical_embedding_covers_finset N).field_range_embedding (MulAction.toPerm γ).toEmbedding),
    combined_gl_invariance p (encard_le_fintype_cover N) _ s γ fun _ => rfl]
  simp
theorem agg_commutes_with_hom {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) :
    limit_of_frobenius_twists p N (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z v)) s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (limit_of_frobenius_twists p N z s) := by
  rw [(canonical_embedding_covers_finset N).P_equals_G_nonzero_q, (canonical_embedding_covers_finset N).P_equals_G_nonzero_q, combined_commutes_with_module_hom]
end entropy_decomposition_determinant.probabilistic_independence_bounds
