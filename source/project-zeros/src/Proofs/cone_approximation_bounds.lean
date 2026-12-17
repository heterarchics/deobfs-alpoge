module

public import Proofs.sieve_approximation_estimate
public import Proofs.approximate_linear_combination
public import Proofs.pairwise_independence_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_sum_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem zero_scalar_mul_eq_id {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) :
    binomial_power_matrix ((0 : ℤ) : R) Z = Z := by
  have h : binomial_lower_triangular_matrix r (0 : R) = 1 := by
    ext i l
    simp only [binomial_lower_triangular_matrix, Matrix.one_apply]
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
    · subst zero_set_degree_bound_degree_bounds_and_linear_dependence; simp
    · simp only [zero_set_degree_bound_degree_bounds_and_linear_dependence, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne zero_set_degree_bound_degree_bounds_and_linear_dependence) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [Int.cast_zero, binomial_power_matrix, h, Matrix.one_mulVec]

private theorem cone_sum_expansion (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : mono_data m) (ha : ∀ α : is_norm_on_R2 κ m, decreasing_truncated_sequence_prop n (a α.2)) (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun o α => E α o) :
    (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
        additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n a (fun o i => E (k, i) o)) =
      span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => w.parallel_set P n (a α.2) (E α) := by
  classical
  have fiberwise_indep := fiberwise_independent hE
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (independent_implies hE) (x := fun α => mollifier_function_construction (w.sys P h7) n (a α.2) (E α))
    fun α => ⟨(additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).apply_satisfies _ (fiberwise_indep α),
      (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).eqv.span_implies (fiberwise_indep α)⟩
  simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
  rw [← Core.core_linear_map]
  congr 1
  rw [convex_hull_like_set.finset_sum_fubini hK (w := fun α : is_norm_on_R2 κ m => mollifier_function_construction (w.sys P h7) n (a α.2) (E α)) hmem]
  rfl

private theorem volume_bound_inequality_cone_evaluation_bounds_2 {G e Λ T N : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (h_meet_step : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans h_ideal_gen_prop
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have h_lower_bound_28 : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := h_meet_step.trans (h_ideal_gen_prop.trans hGX)
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have h_dvd_div : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have h_iter_le : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have h_contradiction : 0 ≤ 2000 * N * S := by positivity
  have h_def_eq_2 : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL h_contradiction
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX h_dvd_div hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have h_scaled_bound_8 : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2 hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) h_scaled_bound_8 (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have h_poly_coeff_nonneg : 0 ≤ 8 * S * N ^ 3 := by positivity
  have H_product_rule : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left h_def_eq_2 h_poly_coeff_nonneg).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have h_ratio_bound_6 : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right H_product_rule h_ratio_bound_6.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) h_lower_bound_28 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem main_approximation_existence_filter_sum_approximation : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : mono_data m) (J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (a α.2))
      (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q), uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : product_finite_type → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        valid_modular_assignment sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.field_map P ((approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B))
          ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
            cone_family_by_option_int (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0))) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_scaled_bound_le_threshold κ m hm hκ Q _ a J B hB
  have ha : ∀ α : is_norm_on_R2 κ m, decreasing_truncated_sequence_prop sc.n (a α.2) := fun α => (J α).iterative_join
  have nested_projection : ∀ α : is_norm_on_R2 κ m, uniform_random_variable fun o => B o α := (indep_pi_iff.mp hB).1
  set x : is_norm_on_R2 κ m → w.A.M.F := fun α => (J α).Y (fun o => B o α) with h_x_def
  set N : ℕ := Fintype.card (is_norm_on_R2 κ m) + 1 with card_def_x
  have term_cyqaoq : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [card_def_x]; push_cast; rw [hc]; nlinarith
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have h_approx_bound_15 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_infimum_bound_2.beta_T_bounds.1.1
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_t_pow_le : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_approx_bound_15 (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h_theta_ineq : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have h_meet_step : (N : ℝ) ≤ sc.T := term_cyqaoq.trans (h_theta_ineq.trans h_scaled_bound_le_threshold)
  have hN1 : (1 : ℝ) ≤ N := by rw [card_def_x]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (is_norm_on_R2 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_sc_bound_3 : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, finite_prod_swap⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α).mean _ (nested_projection α)) (fun α _ => (J α).approx _ (nested_projection α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (volume_bound_inequality_cone_evaluation_bounds_2 hT h_ideal_gen_prop hep he1 hN1 h_meet_step sc.scale_bound)
  simp only [one_smul] at finite_prod_swap
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.univ : Finset (is_norm_on_R2 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O fun o => B o α) →
      dist (w.A.field_map P (x α)) (w.parallel_set P sc.n (a α.2) E) ≤ sc.e)
    fun α _ => (J α).names _ (nested_projection α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_matrix_eq_2
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = N - 1 := by rw [card_def_x]; push_cast; ring
  have h_log_cubed_eq_2 : (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_meet_step hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := sc.ω) h_matrix_eq_2 finite_prod_swap) h_log_cubed_eq_2 ?_
  rintro P _ ⟨hn, hm'⟩ h7 Z one_point_weighted_sum_probabilistic_independence_bounds
  set E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n) := fun α o => Z o α.1 α.2 with h_e_def_3
  have fiberwise_indep : ∀ α, uniform_random_variable (E α) := fiberwise_independent one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_log_height : (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
        cone_family_by_option_int (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0)) =
      span_of_finset_pairwise Finset.univ fun k : Fin κ =>
        additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n a (fun o i => E (k, i) o) := by
    congr 1
    funext k
    simp only [cone_family_by_option_int, cone_with_integer_shift, zero_scalar_mul_eq_id, h_e_def_3]
  rw [h_log_height, cone_sum_expansion w P h7 sc.n a ha E one_point_weighted_sum_probabilistic_independence_bounds.1]
  show dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => x α)) _ ≤ _
  have hsum : dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => x α))
      (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => w.parallel_set P sc.n (a α.2) (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => x α)) (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P (x α)) +
          dist (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P (x α))
            (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => w.parallel_set P sc.n (a α.2) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : is_norm_on_R2 κ m, dist (w.A.field_map P (x α)) (w.parallel_set P sc.n (a α.2) (E α)) :=
          add_le_add hm' (dist_weighted_avg_le_sum_dist _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : is_norm_on_R2 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨fiberwise_indep α, one_point_weighted_sum_probabilistic_independence_bounds.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hfin : 21 * (N : ℝ) * sc.e ≤ sc.T * sc.e := by
    have h42 : 42 * Θ ^ 2 ≤ Θ ^ 6 := by
      have : (42 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
      nlinarith [sq_nonneg Θ]
    calc 21 * (N : ℝ) * sc.e ≤ 21 * (2 * Θ ^ 2) * sc.e := by gcongr
      _ = 42 * Θ ^ 2 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right h42 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold hep.le
  refine hsum.trans (hfin.trans ?_)
  have t_inv_span_singleton : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ valuation_subring_integral]
    nlinarith
  unfold zmod_equidistribution_main.sieve_decay_power
  refine t_inv_span_singleton.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end spectral_character_approximation.Filter.filter_sum_approximation
