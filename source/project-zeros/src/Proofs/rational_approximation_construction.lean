module

public import Proofs.p_adic_sieve_approximation
public import Proofs.approximate_linear_combination
public import Proofs.cone_module_rational_approx

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem smul_sum_commute {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, smul_dist_add, ih]

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

theorem sum_additive {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (span_of_finset_pairwise s u).step_mean = ∑ i ∈ s, (u i).step_mean := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem scalar_mul_rational_approximation_construction (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0)
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    w.parallel_set P n (fun m μ => c * a m μ) E = c • w.parallel_set P n a E := by
  unfold main_construction_data_additive_combinatorics_sieve.parallel_set
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.cone_construction_smul (w.sys P h7) ha c hE, Core.nnonneg_smul]
  · exact (normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c).symm

theorem approximation_property_def_field_sieve_construction.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : prime_weight_structure} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) {V : σ → product_finite_type → ℤ} {x : w.A.M.F}
    (h : w.approximation_property_def_field_sieve_construction ω n ε e τ a V x) (c : ℝ≥0) :
    w.approximation_property_def_field_sieve_construction ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_property_def_field_sieve_construction at h ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have fiberwise_indep : ∀ α, uniform_random_variable (E α) := (indep_pi_iff.1 hE).1
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family at hP' ⊢
  have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (fun m μ => c * a α m μ) (E α)) =
      c • span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (a α) (E α) := by
    rw [smul_sum_commute]
    congr 1
    funext α
    exact w.scalar_mul_rational_approximation_construction P (ha α) c (fiberwise_indep α)
  rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, height_product_bound_height_invariance_and_dependence, normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem main_approximation_product_indexed {σ : Type} [Fintype σ] [DecidableEq σ] {ω : prime_weight_structure} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.approximation_structure_field_sieve_construction ω (q α) n (a α) R B e τ ε) (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (U : ∀ α, product_finite_type → ZMod (q α)) (hU : ∀ α, uniform_random_variable (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)).step_mean = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.approximation_property_def_field_sieve_construction ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lift_vec_to_O (U α)) y) ∧
    w.approximation_property_def_field_sieve_construction ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lift_vec_to_O (U α)) (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have h_sieve_weight_2 : (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)).step_mean = 0 := by
    rw [w.sum_additive]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (J α).mean (U α) (hU α), mul_zero]
  have h_matrix_eq_2 := ω.weight_condition_finset_sum Finset.univ (fun _ => ε)
    (fun α P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop τ E (lift_vec_to_O (U α)) →
      dist (w.A.field_map P ((J α).Y (U α))) (w.parallel_set P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_log_cubed_eq_2 : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have eval_nonzero : w.approximation_property_def_field_sieve_construction ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lift_vec_to_O (U α))
      (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold main_construction_data_additive_combinatorics_sieve.approximation_property_def_field_sieve_construction
    refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.and_complexity _ h_matrix_eq_2 hcomm) h_log_cubed_eq_2 fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have fiberwise_indep : ∀ α, uniform_random_variable (E α) := (indep_pi_iff.1 hE).1
    unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family
    have log_height_bound : ∀ α, dist (c α • w.A.field_map P ((J α).Y (U α)))
        (w.parallel_set P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.scalar_mul_rational_approximation_construction P (ha α) (c α) (fiberwise_indep α), normed_smul_metric_space.dist_smul_nnreal]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨fiberwise_indep α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.field_map P ((J α).Y (U α)))
        (w.parallel_set P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => log_height_bound α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)))
          (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)))
            (span_of_finset_pairwise Finset.univ fun α => c α • w.A.field_map P ((J α).Y (U α))) +
          dist (span_of_finset_pairwise Finset.univ fun α => c α • w.A.field_map P ((J α).Y (U α)))
            (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_weighted_avg_le_sum_dist _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_sieve_weight_2, ?_, eval_nonzero⟩
  obtain ⟨y, hy, h_directed⟩ := happ
  refine ⟨y, hy, h_directed, ?_⟩
  unfold main_construction_data_additive_combinatorics_sieve.approximation_property_def_field_sieve_construction at eval_nonzero ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono _ eval_nonzero le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.field_map P y) (w.cone_module_from_family P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.field_map P y) (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)))
          (w.cone_module_from_family P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((entropy_decomposition_determinant.probabilistic_independence_bounds.restriction_is_contraction P _ _).trans h_directed) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem main_result_product_indexed {σ : Type} [Fintype σ] [DecidableEq σ] (sc : sieve_parameter_context) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.approximation_structure_field_sieve_construction sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α))
    (U : ∀ α, product_finite_type → ZMod (q α)) (hU : ∀ α, uniform_random_variable (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_log_cubed_eq_2 : N * ε + δ ≤ 1 / 10) (h_sum_bound_3 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_extra_8 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.good_reduction_element sc (fun α m μ => c α * a α m μ) (fun α => lift_vec_to_O (U α)) (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_sieve_weight_2, ⟨y, hy, h_directed, _⟩, eval_nonzero⟩ :=
    w.main_approximation_product_indexed J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg valuation_bound_submodule_2 he.le
  unfold main_construction_data_additive_combinatorics_sieve.good_reduction_element
  refine ⟨h_sieve_weight_2, ⟨y, hy.mono hG h_extra_8, by linarith⟩, ?_⟩
  unfold main_construction_data_additive_combinatorics_sieve.approximation_property_def_field_sieve_construction at eval_nonzero
  refine prime_weight_structure.weight_exception_sum_bound.mono _ eval_nonzero h_log_cubed_eq_2 fun P _ hP E hE e_le_tau_pow => ?_
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family at hP
  exact (hP E hE fun α => (e_le_tau_pow α).trans hτ).trans (by linarith)

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
