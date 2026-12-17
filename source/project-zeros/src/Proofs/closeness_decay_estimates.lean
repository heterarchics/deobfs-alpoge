module

public import Proofs.weighted_smul_module
public import Proofs.extractor_injectivity_bounds
public import Proofs.convolution_weight_structure
public import Proofs.gauss_sum_core_bounds
public import Proofs.exceptional_set_distance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.closeness_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction spectral_character_approximation.Pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem power_decay_inequality_closeness_estimates {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have bounded_height_and_index_main_implication : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [bounded_height_and_index_main_implication]
  have choice_2_aI1_n1_le_k0_2T := scaled_power_inequality_core_map_bounds (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem three_term_bound {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have eval_rename_sum_inr_eq_aeval_map : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [eval_rename_sum_inr_eq_aeval_map]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add valuation_subring_integral, Real.rpow_sub valuation_subring_integral, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le, mul_assoc, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have choice_2_aI1_n1_le_k0_2T := scaled_power_inequality_core_map_bounds (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have choice_a_n1_bound := scaled_power_inequality_core_map_bounds (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have card_le_two_pow_T := scaled_power_inequality_core_map_bounds (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem main_closeness_theorem {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α))
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A)) :
    sc.ω.weight_exception_sum_bound (zmod_equidistribution_main.sieve_decay_power sc 5 / 8) fun P =>
      ∀ E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
        (∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.field_map P (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A)))
          ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A)) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  classical
  obtain ⟨field_descent_to_polynomial, h_sep, h_e2_nonneg⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) field_descent_to_polynomial
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with card_def_x
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha_def
  have imaginary_part_inequality : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial) (by norm_num)
  have norm_eq_a : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (spectral_character_approximation.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [spectral_character_approximation.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have g_nonzero_tau := sc.tau_positive_2
  have h_diag : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.scaled_component_has P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := h_sep
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω
    (main_distance_bound_core_map_bounds ⟨field_descent_to_polynomial, h_sep, h_e2_nonneg⟩ v ρ₀ hρ J nonvanishing_log_representation hnm X A h_analytic_2)
    (exceptional_set_distance_bound ⟨field_descent_to_polynomial, h_sep, h_e2_nonneg⟩ v J hnm X A h_analytic_2)) (by simpa [zmod_equidistribution_main.sieve_decay_power] using power_decay_inequality_closeness_estimates field_descent_to_polynomial) ?_
  rintro P h_weighted_homog_sum ⟨spectrum_map_comp, implication_chain⟩ E hE h_eval_ne_prob
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  obtain ⟨E₁, h_indep_36, h_approx_mod_fn, approx_modular_fn_exists⟩ := exists_error_correction X A h_analytic_2 E hE h_eval_ne_prob
  obtain ⟨h_approx_condition, hA, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_36
  have h_analytic_4 := measurable_split_coordinates v h_indep_36
  obtain ⟨hI, hU⟩ := decompose_core_map_bounds h_analytic_4
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → product_finite_type → ZMod ((P : ℕ) ^ sc.n) := fun α o => pair_reverse_or_shift v (E₁ o) α + κ α (A o α)
  have proper_analytic_data_20 : ∀ α, uniform_random_variable (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (hU α)
    exact (Indep.rel_update hF hi fun c => Equiv.addRight (κ α c)).1
  have h_map_embedding_2 : ∀ α, probability_x (fun o => E' α o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o' => add_int_to_zmod (A o') (apply_sieve_equidistribution v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := discrepancy_bound_core_map_bounds v boolean_component_weight X A h_analytic_2 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) approx_modular_fn_exists α
    refine le_trans h (sum_s_w_bounded field_descent_to_polynomial ha_def h_e2_nonneg sc.chain_edge_lengths_positive sc.tau_le_bound_2 ?_ ?_)
    · have reindexed_eq_t : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right norm_eq_a reindexed_eq_t) (by positivity) (by positivity)
    · have coeff_eq_one : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [card_def_x]
      have eval_sum_result : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg valuation_subring_integral.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ coeff_eq_one]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [eval_sum_result]; ring
  have h_scaled_bound_8 : ∀ α, dist (w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α))
      (w.parallel_set P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => implication_chain α (E' α) (proper_analytic_data_20 α) (h_map_embedding_2 α)
  have h_chart_def := (indep_pi_iff (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (h_chart_def.1 α).1
  have valuation_nonneg : span_of_finset_pairwise Finset.univ (fun α => spectral_character_approximation.Pair.wt ρ₀ α • w.parallel_set P sc.n (g α) (E' α)) ⊞₂
        matrix_patch (w.A.res P) (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀) =
      (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (fun α => mollifier_function_construction (w.sys P h7) sc.n (spectral_character_approximation.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        matrix_patch (w.core P).W' (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀)) := by
    rw [Core.additive_probabilistic_independence_bounds, additive_combinatorics_sieve.core_linear_map (w.core P), additive_combinatorics_sieve.core_map_preserves_weighted_sum _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
    rw [Cone.cone_construction_smul (w.sys P h7) (hst α) _ (proper_analytic_data_20 α), Core.nnonneg_smul]
  have h_reduce_poly := convolution_shift_invariance_core_map_bounds (w := w) P h7 sc.n ρ₀ hst hg (fun o => pair_reverse_or_shift v (E₁ o)) A hI hU κ
  have h_convolution_exp := convolution_expansion_with_matrix_mul (w := w) P h7 sc.n v ρ₀ hst E₁ h_approx_condition A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have reindexed_eq_t : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (double_scaled_tau_bounded field_descent_to_polynomial ha_def h_e2_nonneg sc.chain_edge_lengths_positive sc.tau_le_bound_2 g_nonzero_tau)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have h_rpow_bound : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial) (by norm_num)
  have hD := core_map_lipschitz_bound (w := w) P sc.n v (scaled_weighted_family ρ₀ g) (fun φ i => scalar_mul_preserves_bound (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [scaled_weighted_family, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [spectral_character_approximation.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E h_approx_condition hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' h_rpow_bound) h_approx_mod_fn
  have h12 : dist (span_of_finset_pairwise Finset.univ (fun α => spectral_character_approximation.Pair.wt ρ₀ α •
        w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α)) ⊞₂
          matrix_patch (w.A.res P) (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀))
      (span_of_finset_pairwise Finset.univ (fun α => spectral_character_approximation.Pair.wt ρ₀ α • w.parallel_set P sc.n (g α) (E' α)) ⊞₂
        matrix_patch (w.A.res P) (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (spectral_character_approximation.Pair.wt ρ₀ α •
            w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α))
            (spectral_character_approximation.Pair.wt ρ₀ α • w.parallel_set P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [normed_smul_metric_space.dist_smul_nnreal]
          exact mul_le_mul (hwt α) (h_scaled_bound_8 α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [card_def_x]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have h_pos_anti : dist ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E₁ v ⊞₂ weighted_sum_module_element P ρ₀ A))
      ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A)) ≤
      dist ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E₁ v))
        ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v)) := by
    rw [Core.additive_probabilistic_independence_bounds, Core.additive_probabilistic_independence_bounds]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have h_box_finset_sum : span_of_finset_pairwise Finset.univ (fun α => spectral_character_approximation.Pair.wt ρ₀ α • w.parallel_set P sc.n (g α) (E' α)) ⊞₂
        matrix_patch (w.A.res P) (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀) =
      (w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E₁ v ⊞₂ weighted_sum_module_element P ρ₀ A) :=
    valuation_nonneg.trans ((congrArg (w.core P).core_morphism_map h_reduce_poly).trans (congrArg (w.core P).core_morphism_map h_convolution_exp.symm))
  have log_witness_bound : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := opaque_function_bounded field_descent_to_polynomial ha_def (by positivity) ht' log_witness_bound (h_diag P h_weighted_homog_sum)
  have adjoin_map_def : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ norm_eq_a
    rw [card_def_x, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      sqrt_three_tau_power_plus_tau_h ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * sqrt_three_tau_power_plus_tau_h ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [h_box_finset_sum] at h12
  have hfin := three_term_bound field_descent_to_polynomial ha_def spectrum_map_comp h12 (le_trans (le_trans h_pos_anti hD) hz)
  have distance_triangle_ineq := dist_triangle4 (w.A.field_map P (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A)))
    (span_of_finset_pairwise Finset.univ (fun α => spectral_character_approximation.Pair.wt ρ₀ α •
        w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α)) ⊞₂
          matrix_patch (w.A.res P) (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀))
    (span_of_finset_pairwise Finset.univ (fun α => spectral_character_approximation.Pair.wt ρ₀ α • w.parallel_set P sc.n (g α) (E' α)) ⊞₂
        matrix_patch (w.A.res P) (fun α o => A o α) (spectral_character_approximation.Pair.wt ρ₀))
    ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A))
  rw [h_box_finset_sum] at distance_triangle_ineq
  have eval_rename_sum_inr_eq_aeval_map : zmod_equidistribution_main.sieve_decay_power sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [eval_rename_sum_inr_eq_aeval_map]
  exact distance_triangle_ineq.trans hfin


end spectral_character_approximation.sieve_equidistribution.closeness_estimates
