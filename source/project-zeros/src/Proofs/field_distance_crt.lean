module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.gauss_sum_bounds
public import Proofs.entropy_norm_bounds
public import Proofs.large_sieve_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem field_distance_bound_crt_filtration_approximation (h_theta_le_bound_2 : θ ≤ 1) (hT : sieve_condition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (approx_cond_min : w.field_sieve_data sc Q (fun m μ => min (a m μ) θ)) (shifted_approximation_cond : w.field_sieve_data sc Q (fun m μ => a m μ - θ))
    {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q (fun m μ => min (a m μ) θ)} {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q' (fun m μ => a m μ - θ)} (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) (h_range_base : approximation_structure_zmod_equidistribution_main h_shifted_approx_struct)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_shifted_approx_struct.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow analytic_approx (by norm_num)
  have gram_det_result : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.field_sieve_data sc Q₀ b → weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [h] at h1
      simp at h1
    have hw := sc.scaled_component_has P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ sc.n * Real.log sc.Y :=
          self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : structure_with_cell_distance_bound w sc q₀ b), approximation_structure_zmod_equidistribution_main ζ →
      weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ s → ∀ X : product_finite_type → ZMod q₀, uniform_random_variable X → norm_from_origin (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.sq_norm_eq_integral_sq X hX)).2
    have t_inv_span_singleton : 1 / sc.T ≤ 1 := (div_le_one valuation_subring_integral).2 analytic_approx
    have hn := norm_nonneg_normed_cone_structure_3 (ζ.Y X)
    nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E := Z) (E' := X') h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd (E := Z) (E' := X') h_subset_4
  have h_log_bound_81 : Real.log q' ≤ s := by
    have h_q_prime_pos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have pos_power_term : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log h_q_prime_pos h1).trans pair_second_component
  have hF : norm_from_origin (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ≤ s := by
    rw [norm_smul_nnreal]
    have h1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ≤ √s :=
      additive_combinatorics_sieve.character_sum_log_bound w.A.toadmissible_structure_entropy_decomposition_determinant hX' id h_log_bound_81
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_le_bound_2
    have h5 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
    have reduction_coordinate_height_dichotomy := θ.2
    nlinarith
  have hm := hcell h_cell_distance_bound_2 h_zeta_pow (gram_det_result approx_cond_min) Z one_point_weighted_sum_probabilistic_independence_bounds
  have hr := hcell h_shifted_approx_struct h_range_base (gram_det_result shifted_approximation_cond) X' hX'
  have height_product_bound_height_invariance_and_dependence := additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm (h_cell_distance_bound_2.Y Z) (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
  have hd := additive_combinatorics_sieve.dist_le_norm_sum (h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_shifted_approx_struct.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add valuation_subring_integral]
      norm_num
    have eval_sum_result : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h_iterate_product_bound : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have eval_rename_sum_inr_eq_aeval_map : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [eval_rename_sum_inr_eq_aeval_map]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance
