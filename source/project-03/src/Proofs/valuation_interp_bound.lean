module
public import Proofs.partial_fraction_lift
public import Proofs.aeval_ratio_section
public import Proofs.valuation_shift_bounds
public import Proofs.valuation_transcendental_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_separation_of_distinct_roots {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : place_type_measure_minkowski_constructions k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem valuation_polynomial_bound_linear_recurrence_and_polynomial_bounds (P : place_type_measure_minkowski_constructions k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem tower_data_linear_recurrence_and_polynomial_bounds.branch_data_conditions.lagrange_interpolation_sum_vanishes {σ : hyperbolic_graph_data} {β : tower_data_linear_recurrence_and_polynomial_bounds σ} {ξ : K} {sec : σ.poly_degree_bound_structure → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.branch_data_conditions ξ sec π a) (hξ : dual_separation_condition k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ def_zsmul_submodule k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, eval_finite_support_sum k (aeval ξ π) (valuation_indicator_function_linear_recurrence_and_polynomial_bounds (aeval ξ π) (a i)
      (f / dual_derivation k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with h_t_def
  have ht : dual_separation_condition k t := h.coordinate_field_transcendental_separable
  have hD : dual_derivation k ξ t ≠ 0 := (tangent_vector_iff_differential_nonzero hξ).1 ht
  have height_of_finite_family_nonneg : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have h_tendsto_3 : ∀ P : place_type_measure_minkowski_constructions k K, finsupp_valuation k t P = finsupp_valuation k ξ P + P.valuation_log_val (dual_derivation k ξ t) := fun P => by
    have := congrArg (fun D : derivation_structure_standard_etale_charts k K => D P) (additive_char_p_frobenius_coefficients_2 hξ ht)
    simpa only [Finsupp.add_apply, valuation_of_element] using this
  have hf' : f ∈ bounded_element_submodule (((p + 1 : ℕ) : ℤ) • finsupp_valuation k ξ) := hf
  have hq : ∀ P : place_type_measure_minkowski_constructions k K, P.1 (f / dual_derivation k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * finsupp_valuation k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
    · simp
    have house_pow_le_pow_house : (dual_derivation k ξ t ^ (p + 1))⁻¹ = dual_derivation k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have kernel_nonzero : (dual_derivation k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have add_order_eq_n : P.valuation_log_val (f / dual_derivation k ξ t ^ (p + 1)) = P.valuation_log_val f - ((p : ℤ) + 1) * P.valuation_log_val (dual_derivation k ξ t) := by
      rw [div_eq_mul_inv, P.valuation_mul_brunn_minkowski_lattice rational_in_zmultiples_implies_zero kernel_nonzero, house_pow_le_pow_house, P.valuation_pow_additive_valuation_derivation_degree]; push_cast; ring
    have hfP := (mem_bounded_iff_valuation_lower_bound rational_in_zmultiples_implies_zero).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.v_as_polynomial_in_V (div_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero _ hD)), WithZero.exp_le_exp, add_order_eq_n, h_tendsto_3 P]
    nlinarith [hfP]
  set g := f / dual_derivation k ξ t ^ (p + 1) * aeval t E with def_g_def
  have place_bound_3 : ∀ P : place_type_measure_minkowski_constructions k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (finsupp_valuation k t P) := by
    intro P hP
    rw [def_g_def, map_mul]
    by_cases prime_ideal_point : P.1 ξ ≤ 1
    · have h0 : finsupp_valuation k t P = 0 := by rw [eq_char_p_frobenius_coefficients ht]; exact h.valuation_extension_implies_opaque_prop P prime_ideal_point hP
      have fourier_parity : P.1 (aeval t E) ≤ 1 := valuation_polynomial_eval_bound_valuation_derivation_degree P (valuation_polynomial_eval_bound_valuation_derivation_degree P prime_ideal_point π) E
      have neg_j_tau_product := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at neg_j_tau_product
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' neg_j_tau_product fourier_parity
    · obtain ⟨-, total_coeff_degree⟩ := h.infinity P prime_ideal_point
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.valuation_log_val t : ℤ) : k) ≠ 0 := by rw [total_coeff_degree]; push_cast; exact neg_ne_zero.2 hd
      have hW : finsupp_valuation k t P = -(β.d : ℤ) - 1 := by
        rw [eq_char_p_frobenius_coefficients ht, valuation_via_derivation, (valuation_shift_nonzero_and_val P htne hn).2, total_coeff_degree]
      have h_eval_eq_13 : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        valuation_polynomial_bound_linear_recurrence_and_polynomial_bounds P (Int.natCast_nonneg _) (by rw [P.v_as_polynomial_in_V htne, total_coeff_degree, neg_neg]) hE
      refine (mul_le_mul' (hq P) h_eval_eq_13).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, valuation_indicator_function_linear_recurrence_and_polynomial_bounds t (a i) g ∈ valuation_module k K := fun i =>
    bounded_set_finite_exceedance ((polys_coeff_ne_one_finite (height_of_finite_family_nonneg (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, valuation_indicator_function_linear_recurrence_and_polynomial_bounds t (a i) g) ∈ valuation_module k K := Submodule.sum_mem _ fun i _ => hmem i
  have h_prod_bound_2 : ((fun _ => g) - ∑ i, valuation_indicator_function_linear_recurrence_and_polynomial_bounds t (a i) g) ∈ bounded_functional_submodule (finsupp_valuation k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (valuation_separation_of_distinct_roots h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [valuation_indicator_function_linear_recurrence_and_polynomial_bounds, hP i, ↓reduceIte], sub_zero]
      exact place_bound_3 P hP
  have key := derivation_sub_linear_recurrence_and_polynomial_bounds ht (constant_function_bounded g) hsum
  rw [derivation_vanishes_on_kernel_linear_recurrence_and_polynomial_bounds ht h_prod_bound_2, derivation_const_zero_linear_recurrence_and_polynomial_bounds ht] at key
  rw [← derivation_finset_sum ht _ fun i _ => hmem i]
  linear_combination key

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
