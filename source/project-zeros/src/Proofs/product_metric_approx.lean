module
public import Proofs.shear_matrix_equidistribution
public import Proofs.rational_approximation_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.product_metric_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ]

theorem product_metric_triangle {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem multi_sequence_approximation_bound {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (h_s1_le_s : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : prime_weight_structure) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have h_s1_nonneg : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans (by positivity) hδ
  have nonvanishing_log_representation : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have h_not_in_ideal_3 : ∀ i : Fin N, uniform_random_variable fun o => X o i := fun i =>
    ((indep_pi_iff (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (h_not_in_ideal_3 i)
  choose u hu hdu using h'
  have r_nonneg : 0 ≤ R := (hu ⟨0, by omega⟩).range.ball_radius_nonneg_probabilistic_independence_bounds_3 (submodule_index_one w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_last_hyp_2 : D ≤ S := by
    have reduction_coordinate_height_dichotomy : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have h_delta_le_s : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_s1_nonneg h_s1_le_s) hδ
  have h_lambda_nonneg_2 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, boolean_component_weight, h_forall_k_j, -⟩ := rat_approx_finite_set w.f_prime_additive ω hS h_delta_le_s hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_last_hyp_2) h_lambda_nonneg_2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at boolean_component_weight h_forall_k_j
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_reduction_bound : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have h_approx_bound_24 : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 h_reduction_bound (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, boolean_component_weight.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left h_approx_bound_24 (mul_nonneg (by positivity : (0 : ℝ) ≤ N) nonvanishing_log_representation)
    nlinarith
  · have hsum : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (product_metric_triangle _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have distance_triangle_ineq := dist_triangle v (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (span_of_finset_pairwise Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end spectral_character_approximation.matrix_word_data.product_metric_approximation
