module
public import Proofs.decomposition_strategy_data
public import Proofs.weighted_integral_cone
public import Proofs.gauss_sum_bounds
public import Proofs.entropy_norm_bounds
public import Proofs.large_sieve_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem shifted_convolution_distance_bound_distance_entropy_approximation (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {h_height_fn : structure_with_cell_distance_bound w sc q p} {h_special_elem : structure_with_cell_distance_bound w sc q' ((1 - lam) • g')} {h_special_elements : structure_with_cell_distance_bound w sc q ((1 - lam) • g)}
    (h_rank_bound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_height_fn) (last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elem) (h_last_pair : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_special_elements)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (h_height_fn.Y Z ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_special_elem.Y X' ⊞₂ h_special_elements.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg valuation_subring_integral.le _
  have h_log_abs_norm : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.sc_T_lower_bound]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.beta_T_bounds]
  set Q : ℕ := ⌈Real.exp x⌉₊ with q_zero_eq
  have q_pos_3 : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨q_pos_3.ne'⟩
  have h_q_plus_one_bound : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have card_lower_bound_5 : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have hq_bound : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) h_q_plus_one_bound
  have h_log_bound_24 : Real.log Q ≤ s := by
    have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast q_pos_3
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log h_log_height_nonneg_2 h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.theorem_sieve_with_prime_q0 top H.iterative_join.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q hq_bound h_log_bound_24
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h] at h1
    simp at h1
  have hw := sc.scaled_component_has P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have gram_det_result : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ s := by
    intro b main_result_assembled_ultrametric_germ_davenport hbt
    calc weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ sc.n * Real.log sc.Y :=
          self_bound_by_log main_result_assembled_ultrametric_germ_davenport (fun m μ => (hbt m μ).trans (J.le_one m μ)) h_r_bound_le_qy fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := gram_det_result p H.iterative_join.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := gram_det_result ((1 - lam) • g') (fun m => (H.iterative_join.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := gram_det_result ((1 - lam) • g) (fun m => (H.iterative_join.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.g_le_b m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : structure_with_cell_distance_bound w sc q₀ b), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ →
      weighted_integral_sum_additive_combinatorics_sieve sc.n b b ≤ s → ∀ X : product_finite_type → ZMod q₀, uniform_random_variable X → norm_from_origin (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.sq_norm_eq_integral_sq X hX)).2
    have t_inv_span_singleton : 1 / sc.T ≤ 1 := (div_le_one valuation_subring_integral).2 analytic_approx
    have hs1 : 1 ≤ s := Real.one_le_rpow analytic_approx (by norm_num)
    have hn := norm_nonneg_normed_cone_structure_3 (ζ.Y X)
    nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E := Z) (E' := X') h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd (E := Z) (E' := X') h_subset_4
  have h_log_bound_81 : Real.log q' ≤ s := by
    have h_q_prime_pos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log h_q_prime_pos h1).trans (H.nonzero_label.trans hxs)
  have hF : norm_from_origin (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ≤ s := by
    rw [norm_smul_nnreal]
    have h1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ≤ √s := additive_combinatorics_sieve.character_sum_log_bound w.A.toadmissible_structure_entropy_decomposition_determinant hX' id h_log_bound_81
    have hs1 : 1 ≤ s := Real.one_le_rpow analytic_approx (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.node_weight_log_bound
    have h5 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
    have reduction_coordinate_height_dichotomy := lam.2
    nlinarith
  have hp := hcell h_height_fn h_rank_bound_2 hgp Z one_point_weighted_sum_probabilistic_independence_bounds
  have hf := hcell h_special_elem last_pair hgf X' hX'
  have hh := hcell h_special_elements h_last_pair hgh Z one_point_weighted_sum_probabilistic_independence_bounds
  have hA := additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm (h_height_fn.Y Z) (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
  have hB := additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm (h_special_elem.Y X') (h_special_elements.Y Z)
  have hd := additive_combinatorics_sieve.dist_le_norm_sum (h_height_fn.Y Z ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_special_elem.Y X' ⊞₂ h_special_elements.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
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
    have h_iterate_product_bound : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have eval_rename_sum_inr_eq_aeval_map : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [eval_rename_sum_inr_eq_aeval_map]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg valuation_subring_integral.le _
    rw [hsplit]
    nlinarith
  linarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
