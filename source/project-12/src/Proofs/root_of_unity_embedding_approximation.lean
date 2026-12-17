module

public import Proofs.embedding_valuation_properties

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

section admissible_sequence_structure
variable (Λ : chain_threshold_structure K)

theorem q_ne_zero_embedding_weighted_sum_approximation (f : ℕ) : Λ.Q f ≠ 0 := (Λ.Q_pos f).ne'
theorem q_add_mul (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [chain_threshold_structure.Q, pow_add, mul_comm]
theorem q_smul_inv_smul (f : ℕ) (x : weight_support_and_adic_conditions M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (q_ne_zero_embedding_weighted_sum_approximation Λ f), one_smul]
theorem inv_q_smul_smul (f : ℕ) (x : weight_support_and_adic_conditions M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (q_ne_zero_embedding_weighted_sum_approximation Λ f), one_smul]

theorem v_add_compose (f e : ℕ) (s : OnePoint K) : Λ.H_sq_root (f + e) s = Λ.H_sq_root f (Λ.H_sq_root e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem up_v_cancel (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.H_sq_root (f + e) s) = Λ.H_sq_root f s := by
  rw [add_comm, v_add_compose, Λ.up_down_id_one_point]

def v_embedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.H_sq_root f, Function.LeftInverse.injective (Λ.up_down_id_one_point f)⟩

def approximation_step_frobenius_approximation_convergence (f : ℕ) (x : weight_support_and_adic_conditions M) : weight_support_and_adic_conditions M := (Λ.Q f)⁻¹ • step_function_truncate (f * Λ.q ^ f) (Λ.Q f • x)

def data_structure_valuation_approximation_graph (f : ℕ) (w : Fin k → weight_support_and_adic_conditions M) (R : ℕ) : Prop := ∀ v, is_step_function_matrix_step_filtration_foundations (Λ.Q f • w v) R

theorem bounded_by_Q_base (f : ℕ) (y : Fin k → weight_support_and_adic_conditions M) : data_structure_valuation_approximation_graph Λ f (fun v => approximation_step_frobenius_approximation_convergence Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [approximation_step_frobenius_approximation_convergence, q_smul_inv_smul]
  exact exists_bounded_of_nat _ _

variable {Λ} in
theorem data_structure_valuation_approximation_graph.lift {f R : ℕ} {w : Fin k → weight_support_and_adic_conditions M} (h : data_structure_valuation_approximation_graph Λ f w R) (e : ℕ) : data_structure_valuation_approximation_graph Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [q_add_mul, mul_smul]
    exact (h v).smul _

theorem dist_approx_bound_embedding_weighted_sum_approximation (f : ℕ) (x : weight_support_and_adic_conditions M) : dist x (approximation_step_frobenius_approximation_convergence Λ f x) ≤ √M.top_val / Λ.Q f + dist x (x.truncate_step f) := by
  have clip : (Λ.Q f • x).truncate_step (f * Λ.q ^ f : ℕ) = Λ.Q f • x.truncate_step f := by
    rw [← step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_2 (q_ne_zero_embedding_weighted_sum_approximation Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.truncate_step f) (approximation_step_frobenius_approximation_convergence Λ f x) ≤ √M.top_val / Λ.Q f := by
    rw [← inv_q_smul_smul Λ f (x.truncate_step f), approximation_step_frobenius_approximation_convergence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, step_function_truncate, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.truncate_step f) (approximation_step_frobenius_approximation_convergence Λ f x)]

variable [Infinite K]

def approx_construction (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → weight_support_and_adic_conditions M) (R : ℕ) (s : OnePoint K) : weight_support_and_adic_conditions M :=
  (Λ.Q f)⁻¹ • weighted_sum_eval_embedding_weighted_sum_approximation (nd.trans (v_embedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.H_sq_root f s)

def approx_with_base_radius (nd : Fin k ↪ OnePoint K) (y : Fin k → weight_support_and_adic_conditions M) (s : OnePoint K) (f : ℕ) : weight_support_and_adic_conditions M :=
  approx_construction Λ f nd y (f * Λ.q ^ f) s

theorem approx_with_base_radius_unfold (nd : Fin k ↪ OnePoint K) (y : Fin k → weight_support_and_adic_conditions M) (s : OnePoint K) (f : ℕ) :
    approx_with_base_radius Λ nd y s f = approx_construction Λ f nd (fun v => approximation_step_frobenius_approximation_convergence Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [approx_with_base_radius, approx_construction, approx_construction, weighted_sum_eval_embedding_weighted_sum_approximation, diagram_eval_eq_weighted_sum _ _ _ _ _ (constructed_data_vanishes_at_embedding _ _ _) fun v => ?_]
  rw [approximation_step_frobenius_approximation_convergence, q_smul_inv_smul, (exists_bounded_of_nat _ _).step_function_truncate]
  rfl

variable {Λ} in
theorem approx_lipschitz {f R R' : ℕ} {w w' : Fin k → weight_support_and_adic_conditions M} (h : data_structure_valuation_approximation_graph Λ f w R) (h' : data_structure_valuation_approximation_graph Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (approx_construction Λ f nd w R s) (approx_construction Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [approx_construction, approx_construction, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  refine (mul_le_mul_of_nonneg_left (weighted_sum_distance_bound_embedding_weighted_sum_approximation ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).step_function_truncate, (h' v).step_function_truncate, ← normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, inv_q_smul_smul, inv_q_smul_smul]
end admissible_sequence_structure

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => chain_threshold_structure.iterated_frobenius K p

omit [Infinite K] in
theorem q_eq_p_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem q_function_tendsto_atTop : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [q_eq_p_pow, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_z_v (x : weight_support_and_adic_conditions M) : Tendsto (fun f => approximation_step_frobenius_approximation_convergence Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (dist_approx_bound_embedding_weighted_sum_approximation Λ f x)) ?_)
  simpa using ((q_function_tendsto_atTop (K := K) p).const_div_atTop √M.top_val).add (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → weight_support_and_adic_conditions M) (s : OnePoint K)
variable {p}

theorem partial_sum_stable_under_shift {f R : ℕ} {w : Fin k → weight_support_and_adic_conditions M} (h : data_structure_valuation_approximation_graph Λ f w R) (e : ℕ) :
    approx_construction Λ (f + e) nd w (p ^ e * R) s = approx_construction Λ f nd w R s := by
  rw [approx_construction, approx_construction, frobenius_scaling_weighted_sum (nd.trans (v_embedding Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (bilinear_form_nondegenerate_on_S := nd.trans (v_embedding Λ (f + e))) (fun v => (up_v_cancel Λ f e _).symm) fun v => ?_, up_v_cancel,
    ← q_eq_p_pow (K := K), q_add_mul, mul_inv_rev, mul_smul, inv_q_smul_smul]
  rw [(h v).step_function_truncate, ← q_eq_p_pow (K := K), ← mul_smul, ← q_add_mul]
  exact (h.lift e v).step_function_truncate

theorem partial_sum_lipschitz_embedding_weighted_sum_approximation {f f' R R' : ℕ} {w w' : Fin k → weight_support_and_adic_conditions M} (h : data_structure_valuation_approximation_graph Λ f w R) (h' : data_structure_valuation_approximation_graph Λ f' w' R') :
    dist (approx_construction Λ f nd w R s) (approx_construction Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← partial_sum_stable_under_shift nd s h f', ← partial_sum_stable_under_shift nd s h' f, add_comm f' f]
  exact approx_lipschitz (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem approximation_lipschitz_embedding_weighted_sum_approximation (f f' : ℕ) :
    dist (approx_with_base_radius Λ nd y s f) (approx_with_base_radius Λ nd y' s f') ≤ ∑ v, dist (approximation_step_frobenius_approximation_convergence Λ f (y v)) (approximation_step_frobenius_approximation_convergence Λ f' (y' v)) := by
  rw [approx_with_base_radius_unfold, approx_with_base_radius_unfold]
  exact partial_sum_lipschitz_embedding_weighted_sum_approximation nd s (bounded_by_Q_base Λ f y) (bounded_by_Q_base Λ f' y')

theorem approximation_is_cauchy : CauchySeq (approx_with_base_radius Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => approximation_lipschitz_embedding_weighted_sum_approximation nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendsto_z_v p (y v)).comp tendsto_fst).dist ((tendsto_z_v p (y v)).comp tendsto_snd)

variable (p) in
def limit_of_approximation : weight_support_and_adic_conditions M :=
  haveI : Nonempty (weight_support_and_adic_conditions M) := ⟨0⟩
  limUnder atTop (approx_with_base_radius Λ nd y s)

variable (p) in
theorem approximation_converges_to_limit : Tendsto (approx_with_base_radius Λ nd y s) atTop (𝓝 (limit_of_approximation p nd y s)) :=
  haveI := step_function_structure_entropy_decomposition_determinant.is_adic_complete_span_p (L := matrix_over_unit M)
  (approximation_is_cauchy nd y s).tendsto_limUnder

theorem limit_partial_sum_bound {f R : ℕ} {w : Fin k → weight_support_and_adic_conditions M} (h : data_structure_valuation_approximation_graph Λ f w R) :
    dist (limit_of_approximation p nd y s) (approx_construction Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((approximation_converges_to_limit p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_z_v p (y v)).dist tendsto_const_nhds) fun n => by
      rw [approx_with_base_radius_unfold]
      exact partial_sum_lipschitz_embedding_weighted_sum_approximation nd s (bounded_by_Q_base Λ n y) h

theorem limit_equals_partial_sum {f R : ℕ} {w : Fin k → weight_support_and_adic_conditions M} (h : data_structure_valuation_approximation_graph Λ f w R) : limit_of_approximation p nd w s = approx_construction Λ f nd w R s :=
  dist_le_zero.1 (by simpa using limit_partial_sum_bound nd w s h)

variable (p)

theorem limit_lipschitz : dist (limit_of_approximation p nd y s) (limit_of_approximation p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((approximation_converges_to_limit p nd y s).dist (approximation_converges_to_limit p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_z_v p (y v)).dist (tendsto_z_v p (y' v))) fun n =>
      approximation_lipschitz_embedding_weighted_sum_approximation nd y y' s n n

theorem limit_continuous {α : Type*} {l : Filter α} {w : α → Fin k → weight_support_and_adic_conditions M} {y : Fin k → weight_support_and_adic_conditions M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => limit_of_approximation p nd (w n) s) l (𝓝 (limit_of_approximation p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => limit_lipschitz p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
