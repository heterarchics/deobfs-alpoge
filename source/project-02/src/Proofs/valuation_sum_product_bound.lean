import Proofs.gauss_valuation_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

namespace gauss_valuation_coefficient_bounds

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem valuation_sum_product_inequality_gauss_valuation_coefficient_bounds (H : gauss_norm_structure β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (fraction_ring_representation b r) 0 ρ := by
  have hsplit := lagrange_interp_split_by_predicate b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set prod_linear_factors := ∏ j ∈ I, (X - C (b j)) with h_in_mem
  set prod_x_sub_b := ∏ j ∈ O, (X - C (b j)) with h_prod_def
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | h_card_bound_14
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (gauss_val_nonneg H _)
  have h_mem_iff_mul_eq_zero : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have val_le_one_imp_mem : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 h_card_bound_14
  have opaque_X_property_from_group_data : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (h_mem_iff_mul_eq_zero j hj).le, prod_const]
  have h_iterated_deriv_eval : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_linear_factors 0 ρ = ρ ^ I.card := by rw [valuation_product_multiset H b I, opaque_X_property_from_group_data]
  have iterated_derivation_prod : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [valuation_product_multiset H b O]
    exact prod_congr rfl fun j hj => max_eq_right (val_le_one_imp_mem j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := by
    rw [valuation_product_multiset H b O]
  rw [opaque_X_property_from_group_data, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ := by
    have h := coeff_bound_via_house H P (I.card - 1)
    rwa [hP, lagrange_interp_coeff_leading b r I h_card_bound_14] at h
  have hF0 := gauss_val_nonneg H (fraction_ring_representation b r)
  have zero_in_ideal := gauss_val_nonneg H prod_x_sub_b
  have hP0 := gauss_val_nonneg H P
  have v_le_bound_expr : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (fraction_ring_representation b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have r_nonneg := gauss_val_nonneg H R
    have hPQ : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (P * prod_x_sub_b) 0 ρ = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ :=
      H.mul _ _
    have rational_submodule_ext : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (R * prod_linear_factors) 0 ρ = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, h_iterated_deriv_eval]
    have h_finrank_sum_eq : P * prod_x_sub_b = fraction_ring_representation b r - R * prod_linear_factors := by rw [hsplit]; ring
    have finrank_dual_sum : R * prod_linear_factors = fraction_ring_representation b r - P * prod_x_sub_b := by rw [hsplit]; ring
    have h1 := gauss_val_sub_triangle H (fraction_ring_representation b r) (R * prod_linear_factors)
    rw [← h_finrank_sum_eq, hPQ, rational_submodule_ext] at h1
    have h2 := gauss_val_sub_triangle H (fraction_ring_representation b r) (P * prod_x_sub_b)
    rw [← finrank_dual_sum, hPQ, rational_submodule_ext, max_eq_right hlt.le] at h2
    have h_aux_claim :
        val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ * ρ ^ I.card ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := h2
    have intermediate_claim :
        val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have H_product_rule : 0 < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := lt_of_le_of_lt hF0 hlt
    have all_evals_vanish_4 : 0 < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ = 0 := le_antisymm h r_nonneg
      rw [h0, zero_mul] at intermediate_claim
      linarith
    have all_evals_vanish : 0 < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at H_product_rule
      exact lt_irrefl _ H_product_rule
    have obtain_witness_3_2 : 0 < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ = 0 := le_antisymm h zero_in_ideal
      rw [h0, mul_zero] at H_product_rule
      exact lt_irrefl _ H_product_rule
    have hex := linear_map_coefficient_extension H P
    set ring_int_embedding := Nat.find hex with h_ring_int_embedding
    have hj0 : (β (P.coeff ring_int_embedding) : ℝ) * ρ ^ ring_int_embedding = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ := Nat.find_spec hex
    have exists_orthogonal_nilpotent_element : ∀ i < ring_int_embedding, (β (P.coeff i) : ℝ) * ρ ^ i < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (coeff_bound_via_house H P i) (Nat.find_min hex hi)
    have h_mu_ne_zero : ring_int_embedding < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff ring_int_embedding = 0 := lagrange_interp_coeff_vanishes_above_degree b r I ring_int_embedding h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (fraction_ring_representation b r).coeff ring_int_embedding = P.coeff ring_int_embedding * prod_x_sub_b.coeff 0 +
        ((∑ x ∈ (antidiagonal ring_int_embedding).erase (ring_int_embedding, 0), P.coeff x.1 * prod_x_sub_b.coeff x.2) +
          (R * prod_linear_factors).coeff ring_int_embedding) := by
      rw [hsplit, coeff_add, coeff_mul P prod_x_sub_b,
        ← add_sum_erase _ _ (show (ring_int_embedding, 0) ∈ antidiagonal ring_int_embedding from mem_antidiagonal.2 (add_zero ring_int_embedding))]
      ring
    have h_rho_eq : 0 < ρ ^ ring_int_embedding := pow_pos hρ _
    have hc1 : (β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) : ℝ) * ρ ^ ring_int_embedding =
        val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := by
      rw [map_mul, NNReal.coe_mul, h_prod_def, gauss_val_constant_term_product, ← iterated_derivation_prod, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ ring_int_embedding < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ →
        β y < β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy h_rho_eq.le
    have h_decay_positive : 0 < β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal ring_int_embedding).erase (ring_int_embedding, 0), P.coeff x.1 * prod_x_sub_b.coeff x.2) <
        β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) := by
      apply Valuation.map_sum_lt' _ h_decay_positive
      intro x hx
      apply hbound
      obtain ⟨kernel_nonzero, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < ring_int_embedding := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at kernel_nonzero hsum ⊢
        omega
      have e : ρ ^ ring_int_embedding = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := exists_orthogonal_nilpotent_element x.1 hx1
      have h2 := coeff_bound_via_house H prod_x_sub_b x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (prod_x_sub_b.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (prod_x_sub_b.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := mul_lt_mul_of_pos_right h1 obtain_witness_3_2
    have hB : β ((R * prod_linear_factors).coeff ring_int_embedding) < β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ h_decay_positive
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ ring_int_embedding = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := coeff_bound_via_house H R x.1
      have h2 : (β (prod_linear_factors.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        gauss_val_small_roots_coeff_bound H hρ b I h_mem_iff_mul_eq_zero x.2 hx2
      have hn : 0 ≤ (β (prod_linear_factors.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (prod_linear_factors.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (prod_linear_factors.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ * ((β (prod_linear_factors.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 all_evals_vanish_4
        _ ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) P 0 ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ := h_aux_claim
    have hfr : β ((fraction_ring_representation b r).coeff ring_int_embedding) = β (P.coeff ring_int_embedding * prod_x_sub_b.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := coeff_bound_via_house H (fraction_ring_representation b r) ring_int_embedding
    rw [hfr, hc1] at hlast
    linarith
  have house_pow_le_pow_house : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [house_pow_le_pow_house]
  have hS' := mul_le_mul_of_nonneg_right hS zero_in_ideal
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [v_le_bound_expr])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) prod_x_sub_b 0 ρ) := by ring
    _ ≤ ρ * val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (fraction_ring_representation b r) 0 ρ := hk'

end gauss_valuation_coefficient_bounds

open gauss_valuation_coefficient_bounds in
theorem val_condition_c_holds : valuation_extension_to_sum_product_inequality := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := valuation_sum_product_inequality_gauss_valuation_coefficient_bounds H0 hρ (fun i => b i - c) r
  rw [taylor_shift_valuation_eq Hc H0, taylor_shift_lagrange_interp]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end bounded_height_framework.scheme_height_bounds.Val
