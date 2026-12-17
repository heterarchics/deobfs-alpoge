import Proofs.iterate_poly_bound
import Proofs.number_field_height_bounds
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer growth_lower_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

set_option maxHeartbeats 400000 in
open finsupp_weight_filtration in
theorem conditional_lift_preserves_l_equals_one : ideal_scaling_transfer := by
  intro denominator G G' hGG' polynomial_bound_implies_main merge labeled_polynomial_extension input h_denom_nonzero quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d
    g δ C0 r hW hn h_coeff_3 h_bound_47 hsize hcov hδ valuation_compat_2 hr
  classical
  have f_is_additive := height_function_axioms_number_field_p_adic_transfer_3
  have hG := hGG'.1
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_monotone_teichmuller_lift_construction_3 hG g h
  have hle : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hsucc : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_g_le_n_2 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have h_delta_nonneg : 0 < δ := by by_contra! h; nlinarith
  have hr0 : 0 < r := by by_contra! h; nlinarith
  have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun _ h => h
  have hnk : n * k ≤ G^[1] g :=
    (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 n (by omega)) (h0 k (by omega)) (m := 1) (by norm_num)
      (by norm_num)).2
  have h_aeval_eq_zero : n * k + e + card ζ + card φ ≤ G^[2] g := by
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG hnk (h0 (e + card ζ + card φ) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    omega
  obtain ⟨den, cof, num, hden, h_product_bound, hnum, hpres⟩ :=
    labeled_polynomial_extension γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (G^[2] g) hW h_aeval_eq_zero (algebra_bound_monotone (hle 2) hcov)
  rw [hsucc] at hden h_product_bound hnum
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G^[3] g) den cof num hn hW hpres
    (by have := hle 3; omega) (algebra_bound_monotone (hle 3) hcov) hden h_product_bound hnum
  rw [hsucc] at hk'
  obtain ⟨index_type_2, h_shifted_threshold⟩ : ∃ index_type_2 : ℕ, index_type_2 = G (2 * g) * (1 + card (Option (γ ⊕ (σ ⊕ ν))) * g) := ⟨_, rfl⟩
  have h_le_iterate : index_type_2 ≤ G^[4] g := by
    have h2g := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have term_ssveny : G (2 * g) ≤ G^[2] g := by rw [← hsucc]; exact hG.1 (by omega)
    have hm : card (Option (γ ⊕ (σ ⊕ ν))) ≤ G^[1] g := by
      have := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 g le_rfl) (h0 1 hg1) (m := 1) (by norm_num)
        (by norm_num)).1
      simp only [Fintype.card_option, Fintype.card_sum]
      omega
    have filter_eval_clear_denominator := (iterate_sum_product_bound_iterate_coefficient_bounds hG hm (h0 g le_rfl) (m := 2) (by norm_num) (by norm_num)).2
    have term_lbxopb := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 1 hg1) filter_eval_clear_denominator (m := 3) (by norm_num) (by norm_num)).1
    rw [h_shifted_threshold]
    exact (iterate_sum_product_bound_iterate_coefficient_bounds hG term_ssveny term_lbxopb (m := 4) (by norm_num) (by norm_num)).2
  have h_sum_pow_bound : card ζ + card φ + d + n * k ≤ G^[4] g := by
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG hnk (h0 (card ζ + card φ + d) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    have := it (show 2 ≤ 4 by norm_num)
    omega
  obtain ⟨solution_structure_valuation_derivation_core, seminorm_bound, mem_adjoin_inverse_eval⟩ := merge ζ φ d (n * k) (G^[4] g) (index_type_2 : ℝ) h_sum_pow_bound (by exact_mod_cast h_le_iterate)
  rw [hsucc] at seminorm_bound
  obtain ⟨km, final_assembly_result⟩ : ∃ km : ℕ, km = G^[6] g := ⟨_, rfl⟩
  have hkk' : G^[4] g ≤ km := final_assembly_result ▸ it (by norm_num)
  have degree_le_x : k + 1 ≤ km := by
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 k (by omega)) (h0 1 hg1) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have km_pos : 0 < km := by omega
  have seminorm_le_km : solution_structure_valuation_derivation_core ≤ km := final_assembly_result ▸ seminorm_bound.trans (it (by norm_num))
  have h_degree_bound_27 : 2 * d * card (σ ⊕ ν) * g ≤ km := by
    have h_derivation_kernel := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 d (by omega)) (h0 d (by omega)) (m := 1) (by norm_num)
      (by norm_num)).1
    have hc := (iterate_sum_product_bound_iterate_coefficient_bounds hG (show 2 * d ≤ G^[1] g by omega)
      (h0 (card (σ ⊕ ν)) (by rw [Fintype.card_sum]; omega)) (m := 2) (by norm_num) (by norm_num)).2
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG hc (h0 g le_rfl) (m := 3) (by norm_num) (by norm_num)).2
    have := it (show 3 ≤ 6 by norm_num)
    omega
  have h_card_bound_10 : d * card γ ≤ km := by
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 d (by omega)) (h0 (card γ) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).2
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have h_two_g_le_km : 2 * g ≤ km := by
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have card_sum_ineq : n + km + d + e + card (Option γ) + card (independent_pair_structure (σ ⊕ ν) φ) +
      card (non_indep_bounded_is_small ζ φ) + card (Option σ) ≤ G^[7] g := by
    have h_poly_ineq_2 : (g + 2) ^ 3 ≤ G^[1] g :=
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ g + 2)).trans (hG.2 g)
    have h_root_unity_map : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h_prod_bound : n + d + e + card (Option γ) + card (independent_pair_structure (σ ⊕ ν) φ) + card (non_indep_bounded_is_small ζ φ) +
        card (Option σ) ≤ G^[1] g := by
      simp only [number_field_p_adic_transfer.independent_pair_structure, number_field_p_adic_transfer.non_indep_bounded_is_small, Fintype.card_option, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    have := (iterate_sum_product_bound_iterate_coefficient_bounds hG (le_of_eq final_assembly_result) h_prod_bound (m := 7) (by norm_num) (by norm_num)).1
    omega
  have hrM : 1 ≤ ((G^[7] g : ℕ) : ℝ) * r := by
    have : (g : ℝ) ≤ G^[7] g := by exact_mod_cast hle 7
    nlinarith
  obtain ⟨h_main_result_4, rho_le_bound, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (non_indep_bounded_is_small ζ φ) (Option σ) den num
    independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n km d e (G^[7] g) r hn km_pos card_sum_ineq
    (mvpoly_bound_monotone (it (by norm_num)) hden) (fun l => mvpoly_bound_monotone (it (by norm_num)) (hnum l)) hrM
  rw [hsucc] at rho_le_bound
  have h_pos_3 : 0 < h_main_result_4 := by
    by_contra! h
    have : ((G^[8] g : ℕ) : ℝ) * h_main_result_4 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_iterate_le_g_prime : G^[99] g ≤ G' g := hGG'.2 g
  have h_product_lower_bound : (2 * d * card γ + 1) * G^[8] g ≤ G' g := by
    have h1 : 2 * d * card γ + 1 ≤ G^[8] g := by
      have h_derivation_kernel := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 d (by omega)) (h0 d (by omega)) (m := 1)
        (by norm_num) (by norm_num)).1
      have hc := (iterate_sum_product_bound_iterate_coefficient_bounds hG (show 2 * d ≤ G^[1] g by omega) (h0 (card γ) (by omega))
        (m := 2) (by norm_num) (by norm_num)).2
      have := (iterate_sum_product_bound_iterate_coefficient_bounds hG hc (h0 1 hg1) (m := 3) (by norm_num) (by norm_num)).1
      have := it (show 3 ≤ 8 by norm_num)
      omega
    exact ((iterate_sum_product_bound_iterate_coefficient_bounds hG h1 le_rfl (m := 9) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans h_iterate_le_g_prime
  have delta_eq_pderiv : g * (2 * (d + 1) * solution_structure_valuation_derivation_core + 1) ≤ G' g := by
    have h_derivation_kernel := (iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 (d + 1) (by omega)) (h0 (d + 1) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).1
    have hN := (iterate_sum_product_bound_iterate_coefficient_bounds hG (show 2 * (d + 1) ≤ G^[1] g by omega) seminorm_bound (m := 6)
      (by norm_num) (by norm_num)).2
    have hN1 := (iterate_sum_product_bound_iterate_coefficient_bounds hG hN (h0 1 hg1) (m := 7) (by norm_num) (by norm_num)).1
    exact ((iterate_sum_product_bound_iterate_coefficient_bounds hG (h0 g le_rfl) hN1 (m := 8) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans h_iterate_le_g_prime
  have transition_bound : (solution_structure_valuation_derivation_core : ℝ) ≤ km := by exact_mod_cast seminorm_le_km
  have h_det_ne_zero_2 : 2 * d * Fintype.card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast h_degree_bound_27
  have card_plus_two_le_km : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast h_card_bound_10
  have h_km_pos : (0 : ℝ) < km := by exact_mod_cast km_pos
  have h_inv_km_le : 1 / (km : ℝ) ≤ δ / 2 := by
    have : (2 * g : ℝ) ≤ km := by exact_mod_cast h_two_g_le_km
    rw [div_le_div_iff₀ h_km_pos two_pos]
    nlinarith
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ : ∃ product_triple_homomorphism : ℝ,
      product_triple_homomorphism = min 1 (min (h_main_result_4 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * solution_structure_valuation_derivation_core + 1))) := ⟨_, rfl⟩
  have h_pos_4 : 0 < product_triple_homomorphism := by rw [h_delta_bound_4]; positivity
  have h_product_le_one : product_triple_homomorphism ≤ 1 := by rw [h_delta_bound_4]; exact min_le_left _ _
  have hom_bound : product_triple_homomorphism ≤ h_main_result_4 / (2 * d * Fintype.card γ + 1) := by
    rw [h_delta_bound_4]; exact (min_le_right _ _).trans (min_le_left _ _)
  have triple_hom_le_delta : product_triple_homomorphism ≤ δ / (2 * (d + 1) * solution_structure_valuation_derivation_core + 1) := by
    rw [h_delta_bound_4]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_card_product_bound : 2 * d * Fintype.card γ * product_triple_homomorphism ≤ h_main_result_4 := by
    have := (le_div_iff₀ (by positivity)).mp hom_bound
    linear_combination this + h_pos_4.le
  have h_delta_le_rho_delta : ((d : ℝ) + 1) * solution_structure_valuation_derivation_core * product_triple_homomorphism ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp triple_hom_le_delta
    linear_combination this / 2 + h_pos_4.le / 2
  refine ⟨product_triple_homomorphism, ?_, ?_⟩
  · have bound_product_le : ((G^[8] g : ℕ) : ℝ) * (2 * d * card γ + 1) ≤ G' g := by
      rw [mul_comm]; exact_mod_cast h_product_lower_bound
    have h_ineq : (g : ℝ) * (2 * (d + 1) * solution_structure_valuation_derivation_core + 1) ≤ G' g := by exact_mod_cast delta_eq_pderiv
    have one_le_pow_bound : (1 : ℝ) ≤ G' g := by exact_mod_cast hg1.trans ((hle 99).trans h_iterate_le_g_prime)
    have h_pow_nonneg : (0 : ℝ) ≤ G' g := by linarith
    rw [h_delta_bound_4, mul_min_of_nonneg _ _ h_pow_nonneg, mul_min_of_nonneg _ _ h_pow_nonneg, mul_one]
    refine le_min one_le_pow_bound (le_min ?_ ?_)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * d * card γ + 1 : ℝ) ≤ (2 * d * card γ + 1) * ((G^[8] g : ℕ) * h_main_result_4) :=
            le_mul_of_one_le_right (by positivity) rho_le_bound
        _ = ((G^[8] g : ℕ) * (2 * d * card γ + 1)) * h_main_result_4 := by ring
        _ ≤ G' g * h_main_result_4 := mul_le_mul_of_nonneg_right bound_product_le h_pos_3.le
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * (d + 1) * solution_structure_valuation_derivation_core + 1 : ℝ) ≤ (2 * (d + 1) * solution_structure_valuation_derivation_core + 1) * (g * δ) :=
            le_mul_of_one_le_right (by positivity) hδ
        _ = (g * (2 * (d + 1) * solution_structure_valuation_derivation_core + 1)) * δ := by ring
        _ ≤ G' g * δ := mul_le_mul_of_nonneg_right h_ineq h_delta_nonneg.le
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have ball_weighted_finsupp : discr_log_bound_height_bound_monomial_system F ≤ product_triple_homomorphism * J := hdisc
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have j_squared_eq_neg_one : 0 < J := by
    by_contra h
    have : product_triple_homomorphism * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_pos_4.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one
    linarith
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := ball_weighted_finsupp.trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((f_is_additive F).2 x 0).2.2.2.1
  have h_log_house_eq : ∀ m : ℤ, log_house (m : 𝓞 F) = negation_vector m := fun m => ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have gj_nonneg : J ≤ g * J := le_mul_of_one_le_left j_squared_eq_neg_one.le h_g_le_n_2
  have hcg : ∀ j, ht (c j) ≤ g * J := fun j =>
    ((hc j).trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)).trans gj_nonneg
  have divisibility_property_for_object : ∀ l, ht (t l) ≤ g * J := fun l =>
    (h_norm_sq_nonneg l).trans (mul_le_mul_of_nonneg_right valuation_compat_2 j_squared_eq_neg_one.le)
  have ht_le_gj : ht ϑ ≤ g * J := h_threshold_pos.trans (mul_le_mul_of_nonneg_right valuation_compat_2 j_squared_eq_neg_one.le)
  have hz : ∀ f i, ht (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) ≤ index_type_2 * J := fun f i => by
    rw [h_shifted_threshold]; exact height_quotient_bound_iterate_coefficient_bounds quot hJ1 hcov.1 (hcov.2.2.1 f i) hcg divisibility_property_for_object ht_le_gj hD
  have h_bound_22 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) ≤ index_type_2 * J := fun f => ⟨div_ne_zero (hβ f) hD,
    by rw [h_shifted_threshold]; exact height_quotient_bound_iterate_coefficient_bounds quot hJ1 hcov.1 (hcov.2.2.2 f) hcg divisibility_property_for_object ht_le_gj hD⟩
  obtain ⟨key_hypotheses_bundle, linear_expression, denominator_bound_2, denominator_bound, hyc⟩ := denominator F γ c
  obtain ⟨analytic_polynomial_approximation, opaque_satisfies_relation_at_tau, h_denominator_rel, h_denominator_prop, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (product_triple_homomorphism * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, product_triple_homomorphism * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (g * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, g * J := Finset.sum_le_sum fun l _ => divisibility_property_for_object l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_bound_8 : Real.log key_hypotheses_bundle ≤ d * (Fintype.card γ * (product_triple_homomorphism * J)) := by
    rw [← hdR]; exact denominator_bound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have mem_hypothesis : ∀ g, log_house (linear_expression g) ≤ 2 * d * (Fintype.card γ * (product_triple_homomorphism * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have log_prime_ideal_bound : Real.log analytic_polynomial_approximation ≤ d * (Fintype.card (σ ⊕ ν) * (g * J)) := by
    rw [← hdR]; exact h_denominator_prop.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_log_house_bound_6 : ∀ l, log_house (opaque_satisfies_relation_at_tau l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) := fun l => by
    rw [← hdR]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have log_house_eq_log : log_house (key_hypotheses_bundle : 𝓞 F) = Real.log key_hypotheses_bundle := by
    rw [← log_bound_eq_log_nat key_hypotheses_bundle denominator_bound_2, ← h_log_house_eq]; norm_cast
  have log_house_eq : log_house (analytic_polynomial_approximation : 𝓞 F) = Real.log analytic_polynomial_approximation := by
    rw [← log_bound_eq_log_nat analytic_polynomial_approximation h_denominator_rel, ← h_log_house_eq]; norm_cast
  have h_card_bound_13 : 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_det_ne_zero_2 j_squared_eq_neg_one.le
    linarith
  obtain ⟨nn, ww, def_max_delta_term, gg, U, M, μ, h_main_4, obtain_second_component, norm_sq_bound, hyg, h_11, fiber_product, h_bound_26, obtain_witness, omega1_relation, h_last_7, obtain_component_2, hS0, fiber_product_construction,
      hnorm⟩ :=
    mem_adjoin_inverse_eval F hd J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b h_discr_log_le_j hz h_bound_22 hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_nonneg_4 : 0 ≤ h_main_4 := (log_house_nonneg_2 _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1
  have h_sum_nonneg_3 : 0 ≤ obtain_second_component := (log_house_nonneg_2 _).trans (hyg pair_zero_eq_encode_decode_state).1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (analytic_polynomial_approximation : 𝓞 F) opaque_satisfies_relation_at_tau)
    (Sum.elim
      (fun q => if q.2 = 2 then def_max_delta_term q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : non_indep_bounded_is_small ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let def_case_split_term : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (key_hypotheses_bundle : 𝓞 F) linear_expression
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component / J else if q.2 = 3 then (km : ℝ) else h_main_4 / J)
        (fun j => if j = 0 then (km : ℝ) else log_house M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_main_4 / J)
  have hxd : ∀ f s, x (independent_pair_structure.mk_n_pair f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = def_max_delta_term f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP :=
    (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (linear_expression g) = algebraMap (𝓞 F) F (key_hypotheses_bundle : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (opaque_satisfies_relation_at_tau l) = algebraMap (𝓞 F) F (analytic_polynomial_approximation : 𝓞 F) * t l
      rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_4, -, h_p_witness⟩ := hP
  have h_tau := fun j s =>
    bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (ring_hom_from_pq c t 𝒜.D)
    (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f true)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (def_max_delta_term f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f false)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero_3 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h =>
    hu (inj (by rw [h, map_zero]))
  have hunit :
      IsUnit (ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))
        den) := by
    refine h_first_component_4.mpr
      ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero_3 (Nat.cast_ne_zero.mpr denominator_bound_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero_3 (Nat.cast_ne_zero.mpr h_denominator_rel.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero_3 (norm_sq_bound f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero_3 h_bound_26)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero_3 omega1_relation)
    · rw [h_tau, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (ring_hom_from_pq c' x den) =
      ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    split_eval_commutes_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change ring_hom_from_pq c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau, h_tau, hS, det_diophantine]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (solution_structure_valuation_derivation_core : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right transition_bound j_squared_eq_neg_one.le
  have h_extra_2 : 2 * ((d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J))) ≤ h_main_result_4 * J := by
    have := mul_le_mul_of_nonneg_right h_card_product_bound j_squared_eq_neg_one.le
    linear_combination this
  have h_nonneg_product_9 : 0 ≤ (d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (g * J)) := by positivity
  have existence_special_eigenvector : number_field_data_structure_number_field_p_adic_transfer_2 den num km h_main_result_4 J c' def_case_split_term τ (key_hypotheses_bundle : ℤ) := by
    refine ⟨ball_weighted_finsupp.trans (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : product_triple_homomorphism ≤ h_main_result_4 := hom_bound.trans (div_le_self h_pos_3.le
        (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        change log_house (key_hypotheses_bundle : 𝓞 F) ≤ h_main_result_4 * J
        rw [log_house_eq_log]
        linear_combination h_log_bound_8 + h_nonneg_product_9 + h_extra_2
      | some g =>
        change log_house (linear_expression g) ≤ h_main_result_4 * J
        linear_combination mem_hypothesis g + h_extra_2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house (analytic_polynomial_approximation : 𝓞 F) ≤ km * J
          rw [log_house_eq]
          linear_combination log_prime_ideal_bound + hpost + h_card_bound_13
        | some l =>
          exact ⟨(h_log_house_bound_6 l).trans h_card_bound_13, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change log_house (nn f false) ≤ h_main_4 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · change h_main_4 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_11.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (nn f true) ≤ h_main_4 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · change h_main_4 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_11.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (def_max_delta_term f) ≤ obtain_second_component / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change obtain_second_component / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          change log_house (gg f) ≤ km * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change log_house U ≤ km * J
          exact obtain_witness.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · change log_house M / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_7.trans (mul_le_mul_of_nonneg_left h_discr_log_le_j (Nat.cast_nonneg solution_structure_valuation_derivation_core))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house μ ≤ km * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww f s i) ≤ h_main_4 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · change h_main_4 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_11.trans h_seminorm_le
    · intro h0
      have k_nonneg : ring_hom_from_pq c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      change ring_hom_from_pq c' x den * w' l = ring_hom_from_pq c' x (num l)
      apply inj
      rw [map_mul, hden, split_eval_commutes_algebra_map]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr denominator_bound_2.ne', ?_⟩
      rw [log_bound_eq_log_nat key_hypotheses_bundle denominator_bound_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right card_plus_two_le_km j_squared_eq_neg_one.le
      linear_combination h_log_bound_8 + h1 + h2
  have log_sum_bound : 0 ≤ log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_4 / J) := by
    have := log_house_nonneg_2 M
    positivity
  have h_log_bound_12 : ((d : ℝ) * (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_4 / J)) + 1 / km) * J ≤
      negation_vector (Algebra.norm ℤ (def_case_split_term (.inl (.inr (.inr 0))))) := by
    change _ ≤ negation_vector (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_4 / J)) + 1 / km) * J =
        d * log_house M + d * (obtain_second_component + ((n * k : ℕ) : ℝ) * h_main_4) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * log_house M ≤ d * (solution_structure_valuation_derivation_core * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_last_7 (Nat.cast_nonneg d)
    have h_seminorm_bound : ((d : ℝ) + 1) * solution_structure_valuation_derivation_core * discr_log_bound_height_bound_monomial_system F ≤ ((d : ℝ) + 1) * solution_structure_valuation_derivation_core * (product_triple_homomorphism * J) :=
      mul_le_mul_of_nonneg_left ball_weighted_finsupp (by positivity)
    have h_c : ((d : ℝ) + 1) * solution_structure_valuation_derivation_core * product_triple_homomorphism * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_delta_le_rho_delta j_squared_eq_neg_one.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    linear_combination hnorm + horder + h_a + h_seminorm_bound + h_c + h_e
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (key_hypotheses_bundle : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma
        (.inr (.inr 0)) τ
        (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_4 / J)) e km := by
    intro p _ hp h_prime_contains s
    have not_dvd : ¬ p ∣ key_hypotheses_bundle := fun h => h_prime_contains (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (key_hypotheses_bundle : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (key_hypotheses_bundle : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 =
          WittVector.constantCoeff (key_hypotheses_bundle : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => not_dvd ((CharP.cast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p key_hypotheses_bundle).mp h0)
    have hu : s (key_hypotheses_bundle : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_scaling_preservation hI key_hypotheses_bundle linear_expression (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, height_bound_with_discriminant_height_and_lattice_definitions, h_middle, h_extra_32, hQ⟩ := h_bound_47 p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (linear_expression g)) := fun g => by
      change s (linear_expression g) = s (key_hypotheses_bundle : 𝓞 F) * (↑hsN.unit⁻¹ * s (linear_expression g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ h_main_4 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_4 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ s_comp_c_eq m Q A R h height_bound_with_discriminant_height_and_lattice_definitions h_middle h_extra_32 hQ τ (h_main_4 / J) (obtain_second_component / J)
      (div_nonneg h_nonneg_4 j_squared_eq_neg_one.le) hτ km hkk'
  have group_convolution_form := h_polynomial_bound F hd J _ c' def_case_split_term τ (key_hypotheses_bundle : ℤ) existence_special_eigenvector log_sum_bound h_log_bound_12 weighted_monomial_function
  exact diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds f_is_additive _ (analytic_polynomial_approximation : 𝓞 F) (Nat.cast_ne_zero.mpr h_denominator_rel.ne')
    (fun l => opaque_satisfies_relation_at_tau (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l)).1) group_convolution_form


end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
