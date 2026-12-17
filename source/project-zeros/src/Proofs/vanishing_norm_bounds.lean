module

public import Proofs.spectral_frame_parameters
public import Proofs.distance_correction_invariance
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.pairwise_independence_sum
public import Proofs.cone_divergence_independence
public import Proofs.sieve_function_weighted_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.entropy_partition_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem constructed_object_vanishes (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (hX : uniform_random_variable (fun ω k => X k ω)) : (w.build_mf_from_j_x N J X).step_mean = 0 := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
  exact w.sum_vanishes _ _ fun k _ => (J k.1).mean _ ((indep_pi_iff.mp hX).1 k)

theorem constructed_object_vanishes_with_bound (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (hX : uniform_random_variable (fun ω k => X k ω)) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) :
    (w.build_mf_scaled_t N t Ω P A X).step_mean = 0 ∧ norm_from_origin (w.build_mf_scaled_t N t Ω P A X) ≤ t * Real.sqrt (N * A.card * (Real.log P + z)) := by
  classical
  rw [spectral_character_approximation.sieve_error_bounds.sieve_weighted_sum_bounds.weighted_sum_decomposition_sieve_weighted_sum_bounds_3 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun k ω => X k ω)).mp hX
  have hc := fun k => spectral_character_approximation.sieve_error_bounds.sieve_weighted_sum_bounds.scaled_vector_properties w Ω P X hX
    (fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal) k
  refine ⟨w.sum_vanishes _ _ fun k _ => (hc k).1, ?_⟩
  obtain ⟨-, hn, -⟩ := block_2 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have log_witness_bound : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hper : ∀ k : σ × Fin N, norm_from_origin ((if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0 := by
    intro k
    obtain ⟨-, -, hL, h_sum_elim_eq⟩ := hc k
    have one_le_h := entropy_deterministic_map (hU k).1 h_sum_elim_eq
    have h_coeff_vanishes_2 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := additive_combinatorics_sieve.entropy_upper_bound_log_card (hU k).1
    rw [ZMod.card] at h_coeff_vanishes_2
    have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        Real.log (P : ℕ) + z := by
      rw [norm_sq_W_eq_H hL]; linarith [hq k.1]
    rw [norm_smul_nnreal, mul_pow]
    split_ifs with hk
    · rw [Real.coe_toNNReal t ht]
      exact mul_le_mul_of_nonneg_left zmod_two_2 (sq_nonneg _)
    · simp
  have h_factorization_6 : (0 : ℝ) ≤ N * A.card * (Real.log (P : ℕ) + z) := by
    rcases A.eq_empty_or_nonempty with hA | ⟨α, -⟩
    · simp [hA]
    · have h0 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have hz : 0 ≤ Real.log (P : ℕ) + z := by linarith [hq α]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
  have hsum : ∑ k : σ × Fin N, (if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0) =
      t ^ 2 * (N * A.card * (Real.log (P : ℕ) + z)) := by
    have key : ∀ c : ℝ, ∑ k : σ × Fin N, (if k.1 ∈ A then c else 0) = N * A.card * c := by
      intro c
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : σ, ∑ _y : Fin N, (if x ∈ A then c else 0) = N * (if x ∈ A then c else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [key]
    ring
  have h2 : norm_from_origin (span_of_finset_pairwise Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt h_factorization_6, ← hsum]
    exact Finset.sum_le_sum fun k _ => hper k
  calc _ = Real.sqrt (norm_from_origin (span_of_finset_pairwise Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ Real.sqrt ((t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * Real.sqrt (N * A.card * (Real.log P + z)) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

theorem exponential_bound_entropy_partition_approximation {g : Parameters} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) (ht : g.consistent_weighting b)
    (h1 : ∀ m μ, b m μ ≤ 1) : sum_of_integrals n b ≤ n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
  have hβ := g.beta_pos_x
  have fourier_parity : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have hsub : ∀ i < g.K, g.pairing_map i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
    intro i hi μ hμ
    obtain ⟨h1, h2⟩ := hμ
    constructor
    · calc g.β ≤ g.β * Real.exp (i * g.η) :=
            le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le))
        _ < μ := h1
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le)
      have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
  have existence_special_eigenvector : ∀ m μ, (b m μ : ℝ) ≤ (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]; exact_mod_cast h1 m μ
    · rw [Set.indicator_of_notMem hμ, ht.2 m μ (fun i hi h_is_integral_8 => hμ (hsub i hi h_is_integral_8))]; simp
  have hint : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤ g.β * (Real.exp (g.K * g.η) - 1) := by
    intro m
    have complex_structure_sq : Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) ∩ Set.Ioi 0 = Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) :=
      Set.inter_eq_left.2 fun μ h => lt_trans hβ h.1
    calc ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _) ?_
            (Filter.Eventually.of_forall fun μ => existence_special_eigenvector m μ)
          refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, complex_structure_sq, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
      _ = g.β * (Real.exp (g.K * g.η) - 1) := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, complex_structure_sq,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
              (le_mul_of_one_le_right hβ.le fourier_parity)]
          ring
  unfold sum_of_integrals
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ _m ∈ Finset.range n, g.β * (Real.exp (g.K * g.η) - 1) := Finset.sum_le_sum fun m _ => hint m
    _ = n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem scaled_sum_vanishes {ι : Type} (s : Finset ι) (c : ℝ≥0) (p : ι → w.A.M.F) (hp : ∀ i ∈ s, (p i).step_mean = 0) :
    (span_of_finset_pairwise s fun i => c • p i).step_mean = 0 := by
  exact w.sum_zero_mean s (fun _ => c) p hp

theorem prime_pl_coeff_zero (P : Nat.Primes) (n : w.A.X P) : (w.A.pl P).b 0 n = 0 := by
  exact additive_combinatorics_sieve.prime_pl_coeff_zero P n

theorem empty_index_construction_is_zero [IsEmpty σ] (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) : w.build_mf_from_j_x N J X = 0 := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
  rw [Finset.univ_eq_empty]
  simp only [span_of_finset_pairwise, Finset.toList_empty, List.map_nil, List.foldr_nil]

end spectral_character_approximation.entropy_partition_approximation

end
