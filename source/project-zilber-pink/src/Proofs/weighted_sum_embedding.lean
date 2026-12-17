module
public import Proofs.one_point_embedding_data

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

section admissible_sequence_structure
variable (Λ : chain_threshold_structure K)

theorem q_ne_zero_embedding_weighted_sum_approximation (f : ℕ) : Λ.Q f ≠ 0 := (Λ.q_positive f).ne'
theorem Q_add_mul (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [chain_threshold_structure.Q, pow_add, Nat.cast_mul, mul_comm]
theorem Q_smul_inv_smul (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (q_ne_zero_embedding_weighted_sum_approximation Λ f) x
theorem inv_Q_smul_Q_smul (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (q_ne_zero_embedding_weighted_sum_approximation Λ f) x

theorem add_compose (f e : ℕ) (s : OnePoint K) : Λ.factorization_exponent_stability_result (f + e) s = Λ.factorization_exponent_stability_result f (Λ.factorization_exponent_stability_result e s) := by
  simp [chain_threshold_structure.factorization_exponent_stability_result, Function.iterate_add, OnePoint.map_comp]

theorem up_cancel (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.factorization_exponent_stability_result (f + e) s) = Λ.factorization_exponent_stability_result f s := by
  rw [add_comm, add_compose, chain_threshold_structure.up_then_down_is_id]

def embedding_embedding_weighted_sum_approximation (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.factorization_exponent_stability_result f, Function.LeftInverse.injective (Λ.up_then_down_is_id
    f)⟩

def scaled_ker_projection (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : filtration_structure_filtration_weight_decomposition M := (Λ.Q f)⁻¹ • trunc_id_of_bounded (f * Λ.q ^ f) (Λ.Q f • x)

def Parameters (f : ℕ) (w : Fin k → filtration_structure_filtration_weight_decomposition M) (R : ℕ) : Prop := ∀ v, is_step_function_matrix_step_filtration_foundations (Λ.Q f • w v) R

theorem approx_exists_embedding_weighted_sum_approximation (f : ℕ) (y : Fin k → filtration_structure_filtration_weight_decomposition M) : Parameters Λ f (fun v => scaled_ker_projection Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [scaled_ker_projection, Q_smul_inv_smul] using trunc_satisfies_bound (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem Parameters.lift {f R : ℕ} {w : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) (e : ℕ) : Parameters Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [Q_add_mul, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem dist_lift_bound (f : ℕ) (x : filtration_structure_filtration_weight_decomposition M) : dist x (scaled_ker_projection Λ f x) ≤ √M.lift_sum_formula / Λ.Q f + dist x (x.is_rat_trunc f) := by
  have hQ := q_ne_zero_embedding_weighted_sum_approximation Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [chain_threshold_structure.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.is_rat_trunc f) _).trans (add_le_add le_rfl ?_)
  rw [scaled_ker_projection, trunc_id_of_bounded, hc, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_3 hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.is_rat_trunc f)]
  rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def product_sum_eval (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → filtration_structure_filtration_weight_decomposition M) (R : ℕ) (s : OnePoint K) : filtration_structure_filtration_weight_decomposition M :=
  (Λ.Q f)⁻¹ • weighted_sum_eval_embedding_weighted_sum_approximation (nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) (fun v => Λ.Q f • w v) R (Λ.factorization_exponent_stability_result f s)

def approx_with_base_radius (nd : Fin k ↪ OnePoint K) (y : Fin k → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K) (f : ℕ) : filtration_structure_filtration_weight_decomposition M :=
  product_sum_eval Λ f nd y (f * Λ.q ^ f) s

theorem rewrite_embedding_weighted_sum_approximation (nd : Fin k ↪ OnePoint K) (y : Fin k → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K) (f : ℕ) :
    approx_with_base_radius Λ nd y s f = product_sum_eval Λ f nd (fun v => scaled_ker_projection Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [approx_with_base_radius, product_sum_eval]
  rw [← diagram_sum_eval_eq _ _ _ _ (exists_decomposition _ (fun v => Λ.Q f • scaled_ker_projection Λ f (y v)) _) (constructed_data_vanishes _ _ _)]
  · rfl
  intro v
  simpa only [exists_decomposition, scaled_ker_projection, Q_smul_inv_smul] using (trunc_satisfies_bound _ (Λ.Q f • y v)).trunc_id_of_bounded

variable {Λ} in
theorem lipschitz_embedding_weighted_sum_approximation {f R R' : ℕ} {w w' : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) (h' : Parameters Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (product_sum_eval Λ f nd w R s) (product_sum_eval Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [product_sum_eval]
  rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, NNReal.coe_inv]
  grw [sum_distance_bound_embedding_weighted_sum_approximation]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).trunc_id_of_bounded, (h' _).trunc_id_of_bounded, normed_smul_metric_space.dist_smul_eq_mul_dist_v2, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (q_ne_zero_embedding_weighted_sum_approximation Λ f)), one_mul]
end admissible_sequence_structure

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => chain_threshold_structure.main_conclusion_under_induction K p

omit [Infinite K] in
theorem Q_eq_p_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [chain_threshold_structure.Q, chain_threshold_structure.main_conclusion_under_induction]

omit [Infinite K] in
theorem Q_tendsto_atTop : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [Q_eq_p_pow, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem lift_tendsto_identity (x : filtration_structure_filtration_weight_decomposition M) : Tendsto (fun f => scaled_ker_projection Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (dist_lift_bound _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.lift_sum_formula)).div_atTop (Q_tendsto_atTop (K := K) p)
    |>.add (step_function_structure_entropy_decomposition_determinant.shift_approximates_x x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K)
variable {p}

theorem lift_invariant {f R : ℕ} {w : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) (e : ℕ) :
    product_sum_eval Λ (f + e) nd w (p ^ e * R) s = product_sum_eval Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := Q_eq_p_pow p e
  simp only [product_sum_eval]
  rw [weighted_sum_up_scaling (p := p) (e := e) (nd := nd.trans (embedding_embedding_weighted_sum_approximation Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (bilinear_form_nondegenerate_on_S := nd.trans (embedding_embedding_weighted_sum_approximation Λ (f + e))) (h := fun v => (up_cancel _ f e (nd v)).symm),
    up_cancel, Q_add_mul, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (q_ne_zero_embedding_weighted_sum_approximation _ e),
    mul_one]
  intro v
  rw [(h v).trunc_id_of_bounded, Q_add_mul, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).trunc_id_of_bounded

theorem partial_sum_lipschitz_embedding_weighted_sum_approximation {f f' R R' : ℕ} {w w' : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) (h' : Parameters Λ f' w' R') :
    dist (product_sum_eval Λ f nd w R s) (product_sum_eval Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← lift_invariant nd s h f', ← lift_invariant nd s h' f, add_comm f' f]
  exact lipschitz_embedding_weighted_sum_approximation (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem approx_map_lipschitz (f f' : ℕ) :
    dist (approx_with_base_radius Λ nd y s f) (approx_with_base_radius Λ nd y' s f') ≤ ∑ v, dist (scaled_ker_projection Λ f (y v)) (scaled_ker_projection Λ f' (y' v)) := by
  rw [rewrite_embedding_weighted_sum_approximation, rewrite_embedding_weighted_sum_approximation]
  exact partial_sum_lipschitz_embedding_weighted_sum_approximation nd s (approx_exists_embedding_weighted_sum_approximation _ f y) (approx_exists_embedding_weighted_sum_approximation _ f' y')

theorem approx_map_cauchy_seq : CauchySeq (approx_with_base_radius Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (lift_tendsto_identity p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (approx_map_lipschitz nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def limit_of_approximation : filtration_structure_filtration_weight_decomposition M :=
  haveI : Nonempty (filtration_structure_filtration_weight_decomposition M) := ⟨0⟩
  limUnder atTop (approx_with_base_radius Λ nd y s)

variable (p) in
theorem approx_map_tendsto_limit : Tendsto (approx_with_base_radius Λ nd y s) atTop (𝓝 (limit_of_approximation p nd y s)) :=
  (approx_map_cauchy_seq nd y s).tendsto_limUnder

theorem limit_map_approx_bound {f R : ℕ} {w : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w R) :
    dist (limit_of_approximation p nd y s) (product_sum_eval Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((approx_map_tendsto_limit p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (lift_tendsto_identity p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [rewrite_embedding_weighted_sum_approximation]
  exact partial_sum_lipschitz_embedding_weighted_sum_approximation nd s (approx_exists_embedding_weighted_sum_approximation _ g y) h

theorem limit_map_eq_approx {f R : ℕ} {w : Fin k → filtration_structure_filtration_weight_decomposition M} (h : Parameters Λ f w
    R) : limit_of_approximation p nd w s = product_sum_eval Λ f nd w R s :=
  dist_le_zero.1 ((limit_map_approx_bound nd w s h).trans_eq (by simp))

variable (p)

theorem limit_map_lipschitz : dist (limit_of_approximation p nd y s) (limit_of_approximation p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((approx_map_tendsto_limit p nd y s).dist (approx_map_tendsto_limit p nd y' s))
    (tendsto_finsetSum _ fun v _ => (lift_tendsto_identity p (y v)).dist (lift_tendsto_identity p (y' v)))
    fun f => approx_map_lipschitz nd y y' s f f

theorem limit_map_continuous {α : Type*} {l : Filter α} {w : α → Fin k → filtration_structure_filtration_weight_decomposition M} {y : Fin k → filtration_structure_filtration_weight_decomposition M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => limit_of_approximation p nd (w n) s) l (𝓝 (limit_of_approximation p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => limit_map_lipschitz p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
