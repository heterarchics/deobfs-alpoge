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
theorem eq_of_divisor_data {k : ℕ} (D : matrix_step_function_data_structure M k) (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.linear_2 v (embed_pair_at_index (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : evaluate_at_onepoint N z R s = D.mk_step_function_data.support_pair (embed_pair_at_index s) := by
  rw [finset_is_range_of_embedding.eq_of_divisor_data (nd := ⟨nd, nd_injective_of_val_zero D hg⟩) hN]
  exact (diagram_eval_eq_weighted_sum _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).step_function_truncate.symm.trans (congrArg (step_function_truncate R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)
omit [Infinite K] in
theorem frobenius_fixed_point_probabilistic_independence_bounds [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    tensor_decomposition_full p e (onepoint_embedding_zmodp_to_k (K := K) p v) = onepoint_embedding_zmodp_to_k p v ∧ (chain_threshold_structure.iterated_frobenius K p).up e (onepoint_embedding_zmodp_to_k (K := K) p v) = onepoint_embedding_zmodp_to_k p v := by
  have up : (chain_threshold_structure.iterated_frobenius K p).up e (onepoint_embedding_zmodp_to_k (K := K) p v) = onepoint_embedding_zmodp_to_k p v := by
    cases v with
    | infty => rfl
    | coe a => exact (frobenius_up_power_embedding_weighted_sum_approximation_2 p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, tensor_decomposition_full, chain_threshold_structure.down_up_id_one_point, up], up⟩
theorem tendsto_partial_sum : Tendsto (frobenius_twist_evaluation (chain_threshold_structure.iterated_frobenius K p) N z s) atTop (𝓝 (limit_of_frobenius_twists p N z s)) := by
  rw [(canonical_embedding_covers_finset N).measure_reindexing_via_embedding, (canonical_embedding_covers_finset N).wick_reindex_composition]
  exact approximation_converges_to_limit ..
theorem eq_of_bounded_valuation {R : ℕ} (hz : ∀ v ∈ N, is_step_function_matrix_step_filtration_foundations (z v) R) : limit_of_frobenius_twists p N z s = evaluate_at_onepoint N z R s := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).eq_of_divisor_data]
  exact eq_under_rank_condition _ _ _ _ fun v => hz _ ((canonical_embedding_covers_finset N).mem_2 v)
theorem eq_of_divisor_data_no_bound {k : ℕ} (D : matrix_step_function_data_structure M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.linear_2 v (embed_pair_at_index (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : limit_of_frobenius_twists p N z s = D.mk_step_function_data.support_pair (embed_pair_at_index s) := by
  have hR : ∀ v, D.R v ≤ D.total_rank_sum := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [eq_of_bounded_valuation p N z s (R := D.total_rank_sum) fun v boolean_component_weight => ?_, eq_of_divisor_data D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 boolean_component_weight
  exact hz i ▸ (D.int i).mono (hR i)
theorem congr_valuation_probabilistic_independence_bounds (h : ∀ v ∈ N, z v = z' v) : limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N z' s := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).wick_reindex_composition]
  exact congrArg (limit_of_approximation p _ · s) (funext fun v => h _ ((canonical_embedding_covers_finset N).mem_2 v))
theorem extend_finset_zero {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    limit_of_frobenius_twists p N' z s = limit_of_frobenius_twists p N z s := by
  obtain ⟨e, he, off⟩ := (canonical_embedding_covers_finset N).pi_T_nonzero_implies_sigma (canonical_embedding_covers_finset N') h
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N').wick_reindex_composition]
  exact invariant_under_embedding_extension _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((canonical_embedding_covers_finset N').mem_2 w) (off w hw)
theorem dist_agg_le_sum_dist : dist (limit_of_frobenius_twists p N z s) (limit_of_frobenius_twists p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq]
  exact limit_lipschitz ..
theorem agg_zero_eq_zero : limit_of_frobenius_twists p N (fun _ => (0 : weight_support_and_adic_conditions M)) s = 0 := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, invariant_under_embedding_extension p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, combined_fin0_eq_zero]
theorem norm_agg_le_sum_norm : norm_from_origin (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, norm_from_origin (z v) := by
  simpa only [agg_zero_eq_zero, norm_from_origin] using dist_agg_le_sum_dist p N z (fun _ => 0) s
theorem sum_eval_le_agg_eval (u : weight_support_and_adic_conditions M) : ∑ v ∈ N, inner_product_form (z v) u ≤ inner_product_form (limit_of_frobenius_twists p N z s) u := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq]
  exact sum_eval_le_eval_of_sum ..
theorem agg_component_eq_sum : (limit_of_frobenius_twists p N z s).step_mean = ∑ v ∈ N, (z v).step_mean := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq, combined_eq_sum]
theorem agg_component_independent_of_basepoint (s' : OnePoint K) : (limit_of_frobenius_twists p N z s).C_measure_equals = (limit_of_frobenius_twists p N z s').C_measure_equals := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).wick_reindex_composition]
  exact combined_independent_of_s ..
theorem norm_independent_of_basepoint_probabilistic_independence_bounds_2 (s' : OnePoint K) : norm_from_origin (limit_of_frobenius_twists p N z s) = norm_from_origin (limit_of_frobenius_twists p N z s') :=
  (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, agg_component_independent_of_basepoint p N z s s'])
theorem agg_step_monotone (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (limit_of_frobenius_twists p N z s).step a ≤ (limit_of_frobenius_twists p N z' s).step a := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).wick_reindex_composition]
  exact combined_monotone_in_y _ _ _ _ _ (fun v => h _ ((canonical_embedding_covers_finset N).mem_2 v)) a
theorem agg_linear_map (c : OnePoint K → ℝ) :
    limit_of_frobenius_twists p N (fun v => (z v).bounded_shift (c v)) s = (limit_of_frobenius_twists p N z s).bounded_shift (∑ v ∈ N, c v) := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).supported_on_finset_sum_eq, combined_eval_additive]
theorem agg_pair_eq_binary_op [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : limit_of_frobenius_twists p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [finset_is_range_of_embedding.wick_reindex_composition (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], combined_fin2_eq_binary_op]
  rfl
theorem agg_singleton_eq_self (a : OnePoint K) : limit_of_frobenius_twists p {a} z s = z a := by
  rw [finset_is_range_of_embedding.wick_reindex_composition (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    combined_fin1_eq_identity]
  rfl
theorem agg_scaled_by_prime_power [DecidableEq (OnePoint K)] (e : ℕ) :
    limit_of_frobenius_twists p (N.image (tensor_decomposition_full p e)) (fun v => (p : ℝ≥0) ^ e • z ((chain_threshold_structure.iterated_frobenius K p).up e v)) (tensor_decomposition_full p e s) =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p N z s := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, finset_is_range_of_embedding.wick_reindex_composition (N := N.image (tensor_decomposition_full p e)) ((canonical_embedding_covers_finset N).scaled_approximating_set (v_embedding _ e)),
    ← q_eq_p_pow (K := K), ← combined_scaling_simplified]
  simp only [Function.Embedding.trans_apply, v_embedding, Function.Embedding.coeFn_mk, chain_threshold_structure.up_down_id_one_point]
theorem agg_scaled_by_prime_power_zmod [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => (p : ℝ≥0) ^ e • z v) (tensor_decomposition_full p e s) =
      (p : ℝ≥0) ^ e • limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z s := by
  classical
  have fixed : (C.map (onepoint_embedding_zmodp_to_k p)).image (tensor_decomposition_full p e) = C.map (onepoint_embedding_zmodp_to_k (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (frobenius_fixed_point_probabilistic_independence_bounds p e v).1
  rw [← agg_scaled_by_prime_power, fixed]
  refine congr_valuation_probabilistic_independence_bounds _ _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [(frobenius_fixed_point_probabilistic_independence_bounds p e c).2]
theorem agg_gl_invariant [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    limit_of_frobenius_twists p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = limit_of_frobenius_twists p N z s := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition,
    finset_is_range_of_embedding.wick_reindex_composition (N := N.image (γ • ·)) ((canonical_embedding_covers_finset N).scaled_approximating_set (MulAction.toPerm γ).toEmbedding),
    combined_gl_invariance p (finset_embedding_to_fin N) _ s γ fun _ => rfl]
  simp
theorem agg_commutes_with_hom {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    limit_of_frobenius_twists p N (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z v)) s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (limit_of_frobenius_twists p N z s) := by
  rw [(canonical_embedding_covers_finset N).wick_reindex_composition, (canonical_embedding_covers_finset N).wick_reindex_composition, combined_commutes_with_module_hom]
end entropy_decomposition_determinant.probabilistic_independence_bounds
