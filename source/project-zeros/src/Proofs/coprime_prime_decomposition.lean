module

public import Proofs.bilinear_height_bounds
public import Proofs.matroid_filtration_valuation

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem coprime_prime_decomposition_bound (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) y z ≤
        A.defect_term (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := euclidean_step_telescoping_bounds.limit_matrix_convergence (u := fun v => E.u v p)
    (fun v => euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v) (mul_nonneg (by norm_num) (log_two_n_nonneg_bilinear_height_log_bound E.H))
    (pairwise_gcd_log_bound_height_and_prime_bounds E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs hs
    rw [Finset.sum_union hPQ] at this
    unfold weighted_prime_log_sum_height_and_prime_bounds
    linarith
  · rw [matroid_structure_entropy_decomposition_determinant_3.global_pairing_decomposes_over_primes hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.local_log_bilinear_form ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := euclidean_step_telescoping_bounds.pairing_log_bound_euclidean_step_telescoping_bounds ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.local_log_bilinear_form ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem uniform_R_equals_k_times_R {R : ℕ} (hR : ∀ v, E.R v = R) : E.total_rank_sum = k * R := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR]

theorem weighted_variance_inequality (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm_from_origin (E.support_pair (int_pair_to_rat_pair p)).is_rat_of ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 - E.total_rank_sum ^ 2) +
      (E.total_rank_sum + (E.support_pair (int_pair_to_rat_pair p)).step_mean) * ∑ v, (E.R v - (E.z v).step_mean) * ln v := by
  have h_val_ideal := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp ((finite_strict_complete_distance.val_eq_M_val (M := A.M)).trans A.mass) (E.support_pair (int_pair_to_rat_pair p))
  have h_sieve_weight_2 := euclidean_step_telescoping_bounds.equals_sum E hp
  have h_matrix_eq : (E.total_rank_sum : ℝ) = k * R := by exact_mod_cast uniform_R_equals_k_times_R E hR
  have total_rank_sum_eq_2 : (E.total_rank_sum : ℝ) = ∑ v, (E.R v : ℝ) := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).step_mean ∧ (E.R v : ℝ) - (E.z v).step_mean ≤ 2 * R := by
    intro v
    have := euclidean_step_telescoping_bounds.absolute_value_leq_norm (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.total_rank_sum : ℝ) + (E.support_pair (int_pair_to_rat_pair p)).step_mean ∧ (E.total_rank_sum : ℝ) + (E.support_pair (int_pair_to_rat_pair p)).step_mean ≤ 2 * E.total_rank_sum := by
    have := euclidean_step_telescoping_bounds.absolute_value_leq_norm (euclidean_step_telescoping_bounds.bound_at_infinity E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) = E.total_rank_sum - (E.support_pair (int_pair_to_rat_pair p)).step_mean := by
    rw [Finset.sum_sub_distrib, h_sieve_weight_2, total_rank_sum_eq_2]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * (t - δ v) =
      t * (E.total_rank_sum - (E.support_pair (int_pair_to_rat_pair p)).step_mean) - ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have log_height_nonneg : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).step_mean) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY log_height_nonneg (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : (2 * (E.total_rank_sum : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [h_matrix_eq]; ring
  rw [h_val_ideal]
  nlinarith

end additive_combinatorics_sieve.entropy_admissibility
