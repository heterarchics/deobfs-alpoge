import Proofs.prime_power_smooth_sieve
import Proofs.weighted_comb_inequality

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.flat_approximation_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem multilinear_sum_bound_holds : multilinear_sum_bound_prop := by
  intro n σ _ _ α γ kernel_nonzero a ha k p _ _ W η Λ 𝒥 l hK hη eta_bound hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, top_val_eq, parts⟩ := row_ops_weighted_comb.balanced_decomposition_existence kernel_nonzero ha
  have dep : ∀ (l : Λ) m, tag_of (fun j => row_ops_weighted_comb.lift_to_QD η Λ a (α, l, j)) (m + 1) ≤
      tag_of (fun j => row_ops_weighted_comb.lift_to_QD η Λ a (γ, l, j)) m := fun l m => by
    rw [row_ops_weighted_comb.weighted_eval_l2_norm_factorization, row_ops_weighted_comb.weighted_eval_l2_norm_factorization]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, pairing_map 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (row_ops_weighted_comb.span_single E α γ (reduce_mod_p_measure_minkowski_constructions (N v))) (row_ops_weighted_comb.lift_to_QD η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := row_ops_weighted_comb.decompose_mod_pn_via_val (N v)
    simpa only [one_mul, row_ops_weighted_comb.eq_comb_weighted_eval] using row_ops_weighted_comb.comb_invariant_row_op_equals_single_update hE kernel_nonzero 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := row_ops_weighted_comb.gen_sub_iterate hs
  simp only [label]
  rw [row_ops_weighted_comb.eq_comb_weighted_eval, row_ops_weighted_comb.eq_comb_weighted_eval, row_ops_weighted_comb.comb_invariant_row_op_equals_single_update hE kernel_nonzero 𝒥 hβ hχ dep, row_ops_weighted_comb.norm_squared_of_comb_equals_diagonal_bilinear 𝒥 hE, top_val_eq,
    row_ops_weighted_comb.weighted_mean_commutes_with_injective_reindexing hN fun t => 𝒥.comb (row_ops_weighted_comb.span_single E α γ t) (row_ops_weighted_comb.lift_to_QD η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := row_ops_weighted_comb.main_inequality_bound_row_ops_weighted_comb 𝒥 hE kernel_nonzero hK hη eta_bound hl (b := row_ops_weighted_comb.lift_to_QD η Λ b)
    (fun l m => by simp only [row_ops_weighted_comb.distance_p1X_2L, row_ops_weighted_comb.weighted_eval_l2_norm_factorization, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (row_ops_weighted_comb.norm_of_weighted_mean_bounded_by_sum (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    row_ops_weighted_comb.comb_energy_bound 𝒥 (row_ops_weighted_comb.single_row_update_preserves_independence hE kernel_nonzero t) hη eta_bound hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (row_ops_weighted_comb.sqrt_two_pow_j_inv_nonneg hη eta_bound)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := row_ops_weighted_comb.algebraic_inequality_lemma (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (row_ops_weighted_comb.card_L_nonneg hη eta_bound hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

theorem energy_two_sided_bound (n k t J lam L node_ceil_bound card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (left_kernel_of_one_minus_eps : 20 ≤ J)
    (h_t_pow_le_j_2 : t ^ 7 ≤ J) (hL : 0 ≤ L) (h_lower_endpoint_bound : L ≤ lam)
    (h_comp_cond : |node_ceil_bound - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * node_ceil_bound) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * node_ceil_bound) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have eisenstein_lambert_series : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have eta_pos : 0 ≤ t⁻¹ ^ 2 := by positivity
  have h_eta_ne_one : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL h_lower_endpoint_bound 2
  rw [abs_le] at h_comp_cond
  have t_inv_sq_le : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right h_eta_ne_one (sq_nonneg L)
  have threshold_value_diophantine_approximation_bounds_3 : 0 ≤ node_ceil_bound := by nlinarith [sq_nonneg L]
  have h_entropy_bound_6 : node_ceil_bound ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have schwarz_form_and_metric_smoothness : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have spectrum_map_comp : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) spectrum_map_comp 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with q_zero_eq
  have vandermonde_and_nonvanishing : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX schwarz_form_and_metric_smoothness (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have h_j_power_bound : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have eval_rename_sum_inr_eq_aeval_map : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right h_t_pow_le_j_2 (sq_nonneg J)
      nlinarith
    have bounded_rational_projection_from_linear_map : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have e_two_arg_function : 0 ≤ n * lam ^ 2 := by positivity
  have h_expr_eq : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [q_zero_eq]; ring
  have polynomial_decomposition_bounded_height_finiteness : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have iterated_tower_bounds : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left polynomial_decomposition_bounded_height_finiteness e_two_arg_function
  have T1 : t⁻¹ ^ 2 * (n * node_ceil_bound) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_entropy_bound_6 hn) eta_pos
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have coeff_ratio_nonneg : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg e_two_arg_function (div_nonneg vandermonde_and_nonvanishing P0.le)
  rw [h_expr_eq]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * node_ceil_bound) := mul_nonneg eta_pos (mul_nonneg hn threshold_value_diophantine_approximation_bounds_3)
    linarith
  · linarith

theorem multilinear_bound_implies_zeta_bound : hypothesis_implies_zeta_bound_diophantine_sieve_construction_2 := by
  intro twisted_period_cond A d n W
  have hB := W.h_growth_conditions
  have hT := W.good_set_exists
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ W.J := by linarith [hB.U36_one_plus_U_bound]
  have hη := sieve_in_unit_interval hT.cubic_growth_dominance
  obtain ⟨𝒥, jacket_instance, -⟩ := hT.construct_jacket_instance
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ probabilistic_independence_bounds.hi_embedding (inverse_log_squared W.J) x ≤ ((log_pow_ceil W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast log_pow_le_log_pow_ceil)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k kernel_nonzero ha hk
    obtain ⟨hc, h1, h2⟩ := prime_power_bound_smooth_number_sieve_bounds left_kernel_of_one_minus_eps hP
    obtain ⟨h_c0_le_n, hζ⟩ := jacket_instance P h1 h2
    have build_W_prime_M_F_from_E : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := twisted_period_cond kernel_nonzero a ha k (P : ℕ) (A.res P) (inverse_log_squared W.J) W.Λ (𝒥 P h1 h2) ((log_pow_ceil W.b W.J : ℕ) : ℝ) h_c0_le_n hη.1 hη.2
      hl build_W_prime_M_F_from_E
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.U36_one_plus_U_bound; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((log_pow_ceil W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have log_height_division_bound : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((log_pow_ceil W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((log_pow_ceil W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.weighted_sum_bound_smooth_number_sieve_bounds k (∑ q, (a q : ℝ)) = inverse_log_squared W.J * (n * node_ceil_bound W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((log_pow_ceil W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl log_height_division_bound) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.t_lower_bound.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have t_lower_bound_2 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have h_t_pow_le_j_2 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.b_lower_bound; omega)) hB.growth_bound_ineq
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := second_moment_approximation (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := energy_two_sided_bound n k (Real.log W.J) W.J ((log_pow_ceil W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (node_ceil_bound W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) t_lower_bound_2 hB.U36_one_plus_U_bound h_t_pow_le_j_2 hL.le log_pow_le_log_pow_ceil hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end bounded_height_framework.E.flat_approximation_data
