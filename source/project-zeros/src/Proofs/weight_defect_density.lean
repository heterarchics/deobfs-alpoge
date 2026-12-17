module
public import Proofs.coprime_resultant_wronskian

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.frobenius_energy_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime]

def weight_defect (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem degree_one_poly_mobius : max_nat_degree (1 : (ZMod p)[X]) X = 1 := by
  simp [max_nat_degree]

theorem boundary_weight_at_infinity_pair_is_one (v : OnePoint (ZMod p)) : boundary_weight_probabilistic_independence_bounds v 1 (linear_combination_at_point v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem global_weighted_sum_min_formula_for_powers (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    global_weighted_sum a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : max_nat_degree (1 : (ZMod p)[X]) X ≠ 0 := by rw [degree_one_poly_mobius]; exact one_ne_zero
  have total_coeff_degree : max_nat_degree ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [frobenius_polynomial_weights.resultant_pow_mul, degree_one_poly_mobius, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), linear_combination_at_point v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := frobenius_polynomial_weights.coprime_resultant_zero_at_vanishing (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [total_coeff_degree] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have add_order_eq_n : ∀ v : OnePoint (ZMod p),
      boundary_weight_probabilistic_independence_bounds v (p ^ e) (linear_combination_at_point v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := frobenius_polynomial_weights.wronskian_discriminant_scaling hc hD e v
    rw [total_coeff_degree, degree_one_poly_mobius, boundary_weight_at_infinity_pair_is_one, mul_one] at h
    exact h
  simp only [global_weighted_sum, approx_error, id]
  rw [Finset.sum_congr rfl fun v _ => frobenius_polynomial_weights.local_contribution_formula_frobenius_polynomial_weights_3 (a v) v v (hl v)]
  rw [total_coeff_degree]
  simp only [add_order_eq_n]
  push_cast
  ring

theorem min_w_two_minus_w_identity (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_weight_defect :
    Tendsto (fun e => (global_weighted_sum (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (weight_defect N ω)) := by
  have h_sum_elim_eq : (fun e => (global_weighted_sum (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := resultant_weighted_sum_bounds.prime_pow_nonneg e
    rw [map_one, expand_X, ← one_pow (p ^ e), global_weighted_sum_min_formula_for_powers]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [h_sum_elim_eq]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (resultant_weighted_sum_bounds.wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v).min (tendsto_const_nhds.sub (resultant_weighted_sum_bounds.wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v))).sub_const 2
  simpa only [weight_defect, min_w_two_minus_w_identity] using h

theorem positive_defect_implies_characterization (h : 0 < weight_defect N ω) : (limiting_density N ω : ℝ) = weight_defect N ω ∧ stabilization_map_probabilistic_independence_bounds_3 N ω = id := by
  obtain ⟨h1, h2⟩ := coprime_density_and_stabilization N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (tendsto_weight_defect N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (frobenius_polynomial_weights.frobenius_map_is_identity (p := p) 0)

theorem max_defect_zero_le_main : max (weight_defect N ω) 0 ≤ limiting_density N ω := by
  by_cases h : 0 < weight_defect N ω
  · rw [max_eq_left h.le]
    exact (positive_defect_implies_characterization N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem main_le_signed_weight_sum (h : 0 < limiting_density N ω) :
    (limiting_density N ω : ℝ) ≤ ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  obtain ⟨hlim, homogeneous_form_eval_diophantine_approximation_main_2⟩ := tendsto_weighted_ratio_and_equality N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => resultant_weighted_sum_bounds.wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v).sub
      (tendsto_finsetSum _ fun v _ => resultant_weighted_sum_bounds.wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2 h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := resultant_weighted_sum_bounds.prime_pow_nonneg e
  have hle := coprime_weighted_sum_bound (wt p ω e) N (hFG e).1
  rw [he] at hle
  have one_point_weighted_sum_probabilistic_independence_bounds : global_weighted_sum (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * max_nat_degree (F e) (G e) := by positivity
    linarith
  have hle' : (global_weighted_sum (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast one_point_weighted_sum_probabilistic_independence_bounds
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem total_weight_le_double_selected (h : 0 < limiting_density N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with stabilization_map_probabilistic_independence_bounds_3 N ω v = v, (ω v : ℝ) := by
  have h1 := main_le_signed_weight_sum N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => stabilization_map_probabilistic_independence_bounds_3 N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < limiting_density N ω := h
  linarith

open Classical in
theorem extend_weight_to_univ :
    limiting_density Finset.univ (fun v => if v ∈ N then ω v else 0) = limiting_density N ω ∧
      (0 < limiting_density N ω → stabilization_map_probabilistic_independence_bounds_3 Finset.univ (fun v => if v ∈ N then ω v else 0) = stabilization_map_probabilistic_independence_bounds_3 N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with h_omega_ge_half
  have sieve_nonzero_cond : ∀ e (f g : (ZMod p)[X]), global_weighted_sum (wt p ω' e) Finset.univ f g = global_weighted_sum (wt p ω e) N f g := by
    intro e f g
    simp only [global_weighted_sum, approx_error, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
      simp [h_omega_ge_half, wt, boolean_component_weight]
    · intro v _ boolean_component_weight
      have h0 : wt p ω' e v = 0 := by simp [h_omega_ge_half, wt, boolean_component_weight]
      rw [h0, local_contribution]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have h_w_lt_one : ∀ e (f g : (ZMod p)[X]), optimal_coprime_pair (wt p ω' e) Finset.univ f g ↔ optimal_coprime_pair (wt p ω e) N f g := by
    intro e f g
    simp only [optimal_coprime_pair, sieve_nonzero_cond]
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  have fg_instance : ∀ e, optimal_coprime_pair (wt p ω' e) Finset.univ (F e) (G e) := fun e => (h_w_lt_one e _ _).2 (hFG e)
  obtain ⟨hl, boolean_component_weight⟩ := tendsto_weighted_ratio_and_equality N ω F G hFG
  obtain ⟨hl', hv'⟩ := tendsto_weighted_ratio_and_equality Finset.univ ω' F G fg_instance
  simp only [sieve_nonzero_cond] at hl'
  have heq : limiting_density Finset.univ ω' = limiting_density N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, coroot_commutes_with_other_e⟩ := ((boolean_component_weight h).and (hv' (by rw [heq]; exact h))).exists
  exact coroot_commutes_with_other_e.symm.trans he

open Classical in
theorem selected_card_bound (sym_implies : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (weight_defect N ω)) < limiting_density N ω) :
    ((Finset.univ.filter fun v => stabilization_map_probabilistic_independence_bounds_3 N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := resultant_weighted_sum_bounds.exists_coprime_poly_pair ω N
  obtain ⟨hlim, homogeneous_form_eval_diophantine_approximation_main_2⟩ := tendsto_weighted_ratio_and_equality N ω F G hFG
  obtain ⟨hx', h_prod_bound⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', fiber_product_construction⟩ := max_lt_iff.1 h_prod_bound
  have h_delta_2 : 0 < limiting_density N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => weight_defect N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (weight_defect N ω)) := by
    simpa using tendsto_const_nhds.add (resultant_weighted_sum_bounds.geometric_decay_to_zero (p := p) (2 * (N.card : ℝ)))
  have eval_rename_sum_inr_eq_aeval_map := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 fiber_product_construction))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (eval_rename_sum_inr_eq_aeval_map.and (homogeneous_form_eval_diophantine_approximation_main_2 h_delta_2)))).exists
  rw [← h4]
  have h_g3_fixed := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := resultant_weighted_sum_bounds.prime_pow_nonneg e
  have sieve_nonzero_cond : (0 : ℝ) < global_weighted_sum (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have h_omega_ne_zero : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := resultant_weighted_sum_bounds.wt_le_card_weight_encoding_bounds ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have r_nonneg : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : max_nat_degree (F e) (G e) = 0
  · have hfix := fixed_point_card_bound Finset.univ hc (zero_invariant_implies_not_fx hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => reduce_modulo_place (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_eventually, -, complex_sign_to_zmod2, -⟩ := frobenius_decomposition hc hD
  have c1 := frobenius_power_weighted_bound (wt p ω e) N (r := r) hc₀ hW
  have c2 := frobenius_power_sum_bound (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have h_card_bound_27 : (global_weighted_sum (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have s2_computable : (global_weighted_sum (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * max_nat_degree f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [complex_sign_to_zmod2]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : max_nat_degree f₀ g₀ = 1 := by
      have := frobenius_polynomial_weights.resultant_f_times_x_pow_n hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at s2_computable
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left sym_implies hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have pow_nonneg_5 : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have h_deriv_2 : r ≤ e := by
      by_contra hlt
      exact absurd pow_nonneg_5 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have transfer_prop_a : (0 : ℝ) < N.card := by
      by_contra transition_matrix_existence
      have h_zero_ne_k : (N.card : ℝ) ≤ 0 := not_lt.1 transition_matrix_existence
      nlinarith [hpr, h_zero_ne_k, h_card_bound_27, sieve_nonzero_cond]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < global_weighted_sum (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have reduction_coordinate_height_dichotomy := mul_lt_mul_of_pos_right (hA.trans_le h_card_bound_27) hp0
      nlinarith [h5, reduction_coordinate_height_dichotomy, mul_pos hpr hp0]
    have lift_zeros_mod_nilpotent : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB transfer_prop_a.le
    have h_eval_grid_pair_eq : p ^ e < p ^ (r + 1) := by exact_mod_cast lift_zeros_mod_nilpotent
    have has_deriv_re : e ≤ r := by
      by_contra hlt
      exact absurd h_eval_grid_pair_eq (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have hasFDeriv_re_of_hasDerivAt : r = e := le_antisymm h_deriv_2 has_deriv_re
    have matrix_divisibility_implies_subspace_preservation := unit_invariant_min_bound (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, hasFDeriv_re_of_hasDerivAt] at matrix_divisibility_implies_subspace_preservation
    have avg_point_eq : (global_weighted_sum (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast matrix_divisibility_implies_subspace_preservation
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := resultant_weighted_sum_bounds.wt_le_card_weight_encoding_bounds ω e v
      have hl := resultant_weighted_sum_bounds.wt_normalized_lower_bound_resultant_weighted_sum_bounds_3 ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have place_product_eq : (p : ℝ) ^ e * weight_defect N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [weight_defect, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← min_w_two_minus_w_identity, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have group_action_jet_smoothness := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at group_action_jet_smoothness
    have h_weighted_sum_bound_2 : (p : ℝ) ^ e * weight_defect N ω + 2 * N.card < global_weighted_sum (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 h_g3_fixed
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := fixed_point_card_bound Finset.univ hc₀ hX
    have numerator_block_neg : ((Finset.univ.filter fun v => reduce_modulo_place f₀ g₀ v = v).card : ℝ) ≤ max_nat_degree f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * max_nat_degree f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * max_nat_degree f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le h_omega_ne_zero
    have hC : (p : ℝ) ^ r * (2 * x * max_nat_degree f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (max_nat_degree f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem uniform_weight_bound (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (limit_delta_constant_weight N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have transfer_prop_a : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine frobenius_polynomial_weights.limit_bounded_by_uniform_bound N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := resultant_weighted_sum_bounds.prime_pow_nonneg e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : max_nat_degree f g = 0
  · have h0 := frobenius_polynomial_weights.sum_local_zero_resultant_bound (frobenius_polynomial_weights.tag_of p w e) N hc hD
    have k_nonneg : (global_weighted_sum (fun _ => frobenius_polynomial_weights.tag_of p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * frobenius_polynomial_weights.tag_of p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * frobenius_polynomial_weights.tag_of p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_eventually, -, -, -⟩ := frobenius_decomposition hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with positive_definite_lattice_reduction_holds | positive_definite_lattice_reduction_holds
  · have c2 := frobenius_power_sum_bound (fun _ => frobenius_polynomial_weights.tag_of p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have s2_computable : (global_weighted_sum (fun _ => frobenius_polynomial_weights.tag_of p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (frobenius_polynomial_weights.tag_of p w e : ℝ) - 2 * (p : ℝ) ^ r * max_nat_degree f₀ g₀ := by exact_mod_cast c2
    have hl := frobenius_polynomial_weights.upper_bound_frobenius_polynomial_weights p w e
    have hA : (N.card : ℝ) * frobenius_polynomial_weights.tag_of p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * max_nat_degree f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 positive_definite_lattice_reduction_holds
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * max_nat_degree f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast h_eventually) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := frobenius_power_weighted_bound (fun _ => frobenius_polynomial_weights.tag_of p w e) N (r := r) hc₀ hW
    have h_card_bound_27 : (global_weighted_sum (fun _ => frobenius_polynomial_weights.tag_of p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 positive_definite_lattice_reduction_holds
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem uniform_weight_small_bound (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (limit_delta_constant_weight N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (uniform_weight_bound N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end additive_combinatorics_sieve.frobenius_energy_measure
