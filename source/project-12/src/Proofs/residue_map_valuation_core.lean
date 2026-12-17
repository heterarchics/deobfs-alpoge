import Proofs.witt_vector_filtration_2
import Proofs.valuation_weight_residue

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main valuation_derivation_core

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : complex_structure_derivation_valuation_complex 2 K F D} {f g : F}
theorem additive_valuation_geometric_conditions (a : f ∈ S.base_valuation.valuationSubring) (b : g ∈ S.base_valuation.valuationSubring) : int_to_zmod_reduction S (f + g) = int_to_zmod_reduction S f + int_to_zmod_reduction S g := residue_map_add_valuation_derivation_core a b
theorem subtractive_valuation_geometric_conditions (a : f ∈ S.base_valuation.valuationSubring) (b : g ∈ S.base_valuation.valuationSubring) : int_to_zmod_reduction S (f - g) = int_to_zmod_reduction S f - int_to_zmod_reduction S g := residue_map_sub_valuation_derivation_core a b
theorem multiplicative_valuation_geometric_conditions (a : f ∈ S.base_valuation.valuationSubring) (b : g ∈ S.base_valuation.valuationSubring) : int_to_zmod_reduction S (f * g) = int_to_zmod_reduction S f * int_to_zmod_reduction S g := residue_map_mul_valuation_derivation_core a b
theorem pow_valuation_geometric_conditions (a : f ∈ S.base_valuation.valuationSubring) (n : ℕ) : int_to_zmod_reduction S (f ^ n) = int_to_zmod_reduction S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, residue_map_one_valuation_derivation_core]
  | succ n ih => rw [pow_succ, pow_succ, multiplicative_valuation_geometric_conditions (pow_mem a n) a, ih]
theorem two_eq_zero_x : int_to_zmod_reduction S 2 = 0 := residue_map_of_lt_one two_has_norm_lt_one
theorem zero_eq_zero_valuation_geometric_conditions : int_to_zmod_reduction S 0 = 0 := residue_map_of_lt_one (by simp)
theorem two_eq_zero_in : (2 : eta_inequality_chain_bound S) = 0 := by
  rw [← one_add_one_eq_two, ← residue_map_one_valuation_derivation_core, ← additive_valuation_geometric_conditions (one_mem _) (one_mem _), one_add_one_eq_two, two_eq_zero_x]
theorem alg_closed_sqrt_in_base {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : approximation_sequence 2 S.base_valuation δ) (fr : q_add_mul_structure S.base_valuation δ q)
omit [CharZero F] in
include fr in
theorem q_maps_into_valuation_subring (a : f ∈ S.base_valuation.valuationSubring) : q f ∈ S.base_valuation.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem delta_addition_formula (a : f ∈ S.base_valuation.valuationSubring) (b : g ∈ S.base_valuation.valuationSubring) : ∃ r ∈ S.base_valuation.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ int_to_zmod_reduction S r ^ 2 = int_to_zmod_reduction S (q (f + g)) + int_to_zmod_reduction S (q f) + int_to_zmod_reduction S (q g) + int_to_zmod_reduction S f * int_to_zmod_reduction S g := by
  obtain ⟨r, hr, e⟩ := delta_add_mod_valuation_subring ap (z := 1) (a.trans_eq S.base_valuation.map_one.symm) (b.trans_eq S.base_valuation.map_one.symm)
  have h := residue_map_of_lt_one ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le two_has_norm_lt_one (pow_le_one' (max_le a b) 2)))
  have := q_maps_into_valuation_subring fr a; have := q_maps_into_valuation_subring fr b; have := q_maps_into_valuation_subring fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at h
  exact ⟨r, hr, by linear_combination e, by c2 (two_eq_zero_in (S := S)), h⟩
theorem delta_product_formula (a : f ∈ S.base_valuation.valuationSubring) (b : g ∈ S.base_valuation.valuationSubring) : ∃ r ∈ S.base_valuation.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      int_to_zmod_reduction S r ^ 2 = int_to_zmod_reduction S (q (f * g)) + int_to_zmod_reduction S f ^ 2 * int_to_zmod_reduction S (q g) + int_to_zmod_reduction S g ^ 2 * int_to_zmod_reduction S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.base_valuation.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := delta_mul_levniz_rule ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := residue_map_of_lt_one ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le two_has_norm_lt_one (pow_le_one' (mul_le_one' a b) 2)))
  have := q_maps_into_valuation_subring fr a; have := q_maps_into_valuation_subring fr b; have := q_maps_into_valuation_subring fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at h
  exact ⟨r, hr, e, by c2 (two_eq_zero_in (S := S)), h⟩
theorem delta_product_with_square_root {s t n k : F} (a : g ∈ S.base_valuation.valuationSubring) (b : t ∈ S.base_valuation.valuationSubring)
    (c : k ∈ S.base_valuation.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.base_valuation.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      int_to_zmod_reduction S r ^ 2 = int_to_zmod_reduction S (q (g * t)) + int_to_zmod_reduction S t ^ 2 * int_to_zmod_reduction S (q g) + int_to_zmod_reduction S g ^ 2 * int_to_zmod_reduction S k ^ 2 := by
  have over_spec_of : s ∈ S.base_valuation.valuationSubring := alg_closed_sqrt_in_base (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := delta_product_formula ap fr a b
  obtain ⟨r', hr', ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map⟩ := delta_product_formula ap fr over_spec_of over_spec_of
  rw [hs] at ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * ratio_bilinear_derivation_difference + g * hk, ?_⟩
  simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core]
  c2 (two_eq_zero_in (S := S)), e2 + int_to_zmod_reduction S g ^ 2 * bounded_rational_projection_from_linear_map
variable {u θ η s k : Fin 4 → F} (h : main_hypothesis_structure_valuation_geometric_conditions_2 E u θ η S.base_valuation 1) (hz : S.base_valuation (1 ^ 7 * test_polynomial E u θ) ≤ S.base_valuation 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.base_valuation.valuationSubring)
  (hH : S.base_valuation (submodule_x E δ q (neg_u_ratio u 0) (neg_u_ratio u 1)) < 1 ∧ S.base_valuation (submodule_x E δ q (neg_u_ratio u 1) (neg_u_ratio u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem product_space_construction : (∀ i, S.base_valuation (neg_u_ratio u i) = 1) ∧ ∀ i, i ≠ 3 → S.base_valuation (difference_minus_theta_gap E u θ i 3) ≤ S.base_valuation 2 ∧ S.base_valuation (difference_of_coordinate_projections E u i 3) = 1 ∧
    int_to_zmod_reduction S (difference_of_coordinate_projections E u i 3) = int_to_zmod_reduction S (θ i - θ 3) := by
  refine ⟨all_four_holds (by simpa using h.nested_aeval_evaluation_map) h.g1 h.g2 (by simp [neg_u_ratio, h.ne]), fun i hi => ?_⟩
  have a : S.base_valuation (difference_minus_theta_gap E u θ i 3) ≤ S.base_valuation 2 := all_four_holds (P := fun i => S.base_valuation (difference_minus_theta_gap E u θ i 3) ≤ S.base_valuation 2) (by simpa using h.zeta_eval_pair)
    h.p1 h.p2 (by simp [difference_minus_theta_gap, difference_of_coordinate_projections]) i
  have b := unit_preservation_under_close_approx h.two (h.un i 3 hi) a
  exact ⟨a, b, (residue_map_eq_iff_lt_one b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem cross_product_residue_identity {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.base_valuation (submodule_x E δ q (neg_u_ratio u i) (neg_u_ratio u j)) < 1) :
    ∃ r ∈ S.base_valuation.valuationSubring, finsupp_zmod_p_pow E u θ η δ i * difference_of_coordinate_projections E u j 3 - finsupp_zmod_p_pow E u θ η δ j * difference_of_coordinate_projections E u i 3 = 2 * r ∧
      int_to_zmod_reduction S r ^ 2 = int_to_zmod_reduction S (q (neg_u_ratio u i) * (neg_u_ratio u i)⁻¹ ^ 2) * int_to_zmod_reduction S (θ j - θ 3) ^ 2 +
        int_to_zmod_reduction S (q (neg_u_ratio u j) * (neg_u_ratio u j)⁻¹ ^ 2) * int_to_zmod_reduction S (θ i - θ 3) ^ 2 + int_to_zmod_reduction S (θ i - θ 3) * int_to_zmod_reduction S (θ j - θ 3) := by
  obtain ⟨u1, primrec_snd_unpair⟩ := product_space_construction h
  have a : ∀ i, q (neg_u_ratio u i) * (neg_u_ratio u i)⁻¹ ^ 2 ∈ S.base_valuation.valuationSubring := fun i =>
    mul_mem (q_maps_into_valuation_subring fr (u1 i).le) (pow_mem (unit_valuation_inverse_in_subring (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have g23_has_valuation_one : difference_of_coordinate_projections E u i 3 ∈ S.base_valuation.valuationSubring := (primrec_snd_unpair i hi).2.1.le
  have product_le_exponential : difference_of_coordinate_projections E u j 3 ∈ S.base_valuation.valuationSubring := (primrec_snd_unpair j hj).2.1.le
  rw [submodule_x, h.tofour_element_configuration.eval_of_permuted_equals_coefficient, h.tofour_element_configuration.eval_of_permuted_equals_coefficient, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (primrec_snd_unpair i hi).2.2, ← (primrec_snd_unpair j hj).2.2]
  generalize q (neg_u_ratio u i) * (neg_u_ratio u i)⁻¹ ^ 2 = x at *
  generalize q (neg_u_ratio u j) * (neg_u_ratio u j)⁻¹ ^ 2 = y at *
  have ring_hom : delta_symbol_half E δ (neg_u_ratio u i) (neg_u_ratio u j) ∈ S.base_valuation.valuationSubring := alg_closed_sqrt_in_base (by
    exact (congrArg S.base_valuation (by ring)).trans_le (S.base_valuation.map_sub_le H.le
      (show x * difference_of_coordinate_projections E u j 3 ^ 2 + y * difference_of_coordinate_projections E u i 3 ^ 2 + difference_of_coordinate_projections E u i 3 * difference_of_coordinate_projections E u j 3 ∈ S.base_valuation.valuationSubring by vr)))
  have H' := residue_map_of_lt_one H
  simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at H'
  refine ⟨_, ring_hom, ?_, by c2 (two_eq_zero_in (S := S)), H'⟩
  have := h.tofour_element_configuration.permuted_u_nonzero i; have := h.tofour_element_configuration.permuted_u_nonzero j
  simp only [delta_symbol_half, symbol, finsupp_zmod_p_pow, h.tofour_element_configuration.eval_permuted_u_factorization]
  generalize expression_valuation_geometric_conditions_3 E u θ η δ / cross_diff_1_2 E u = ρ
  field_simp; ring
include h hz hs
theorem main_sum_residue_identity : ∃ r ∈ S.base_valuation.valuationSubring, neg_u_ratio u 0 * lambda_squared_times_ratio E u θ η δ * (cross_diff_1_2 E u)⁻¹ +
    difference_of_coordinate_projections E u 0 3 * neg_u_ratio u 0 * finsupp_zmod_p_pow E u θ η δ 0 + difference_of_coordinate_projections E u 1 3 * neg_u_ratio u 1 * finsupp_zmod_p_pow E u θ η δ 1 + difference_of_coordinate_projections E u 2 3 * neg_u_ratio u 2 * finsupp_zmod_p_pow E u θ η δ 2 = 2 * r ∧
    int_to_zmod_reduction S r ^ 2 = int_to_zmod_reduction S (neg_u_ratio u 0) * int_to_zmod_reduction S (θ 0 - θ 3) * (int_to_zmod_reduction S (neg_u_ratio u 1) * int_to_zmod_reduction S (θ 1 - θ 3)) +
      (int_to_zmod_reduction S (neg_u_ratio u 0) * int_to_zmod_reduction S (θ 0 - θ 3) + int_to_zmod_reduction S (neg_u_ratio u 1) * int_to_zmod_reduction S (θ 1 - θ 3)) * (int_to_zmod_reduction S (neg_u_ratio u 2) * int_to_zmod_reduction S (θ 2 - θ 3)) +
      int_to_zmod_reduction S (θ 0 - θ 3) ^ 2 * int_to_zmod_reduction S (q (neg_u_ratio u 0)) + int_to_zmod_reduction S (θ 1 - θ 3) ^ 2 * int_to_zmod_reduction S (q (neg_u_ratio u 1)) +
      int_to_zmod_reduction S (θ 2 - θ 3) ^ 2 * int_to_zmod_reduction S (q (neg_u_ratio u 2)) + int_to_zmod_reduction S (neg_u_ratio u 0) ^ 2 * int_to_zmod_reduction S (k 0) ^ 2 + int_to_zmod_reduction S (neg_u_ratio u 1) ^ 2 * int_to_zmod_reduction S (k 1) ^ 2 +
      int_to_zmod_reduction S (neg_u_ratio u 2) ^ 2 * int_to_zmod_reduction S (k 2) ^ 2 := by
  obtain ⟨u1, primrec_snd_unpair⟩ := product_space_construction h
  have permuted_u_nonzero : neg_u_ratio u 0 ∈ S.base_valuation.valuationSubring := (u1 0).le
  have g1 : neg_u_ratio u 1 ∈ S.base_valuation.valuationSubring := (u1 1).le
  have g2 : neg_u_ratio u 2 ∈ S.base_valuation.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.base_valuation.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.base_valuation.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.base_valuation.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨sum_three_permuted_u_equals_one, _, a0, index_three⟩ := delta_product_with_square_root ap fr permuted_u_nonzero t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, g23_has_valuation_one⟩ := delta_product_with_square_root ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, product_le_exponential⟩ := delta_product_with_square_root ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨real_inequality_convexity, _, a3, card_le_two_pow_threshold⟩ := delta_addition_formula ap fr (mul_mem permuted_u_nonzero t0) (mul_mem g1 t1)
  obtain ⟨zmod4_eval_ring_hom, _, a_le_t_minus_invR_times_J_with_Q, complex_expression_le_bound⟩ := delta_addition_formula ap fr (add_mem (mul_mem permuted_u_nonzero t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.base_valuation (neg_u_ratio u i * difference_minus_theta_gap E u θ i 3) ≤ S.base_valuation 2 ∧ ∃ r ∈ S.base_valuation.valuationSubring, δ (neg_u_ratio u i * difference_minus_theta_gap E u θ i 3) =
      neg_u_ratio u i * δ (difference_minus_theta_gap E u θ i 3) + difference_minus_theta_gap E u θ i 3 * δ (neg_u_ratio u i) + 4 * r := fun i hi => by
    have c : S.base_valuation (neg_u_ratio u i * difference_minus_theta_gap E u θ i 3) ≤ S.base_valuation 2 := by rw [map_mul, u1, one_mul]; exact (primrec_snd_unpair i hi).1
    obtain ⟨r, hr, e⟩ := delta_mul_levniz_rule ap (neg_u_ratio u i) (difference_minus_theta_gap E u θ i 3)
    obtain ⟨r', hr', e'⟩ := valuation_le_implies_subring_multiple c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, s2_computable⟩ := p 2 (by decide)
  have two_pow_le_ack_three := S.base_valuation.map_add_le p0 p1
  have pow_four_le_two_pow := S.base_valuation.map_add_le two_pow_le_ack_three p2
  have poly_grade : S.base_valuation (entries_in_ring_of_integers E u) ≤ S.base_valuation 2 := by simpa using h.poly_grade
  obtain ⟨main_theorem_chain_2_main_implication_chains, _, matrix_divisibility_implies_subspace_preservation⟩ := delta_add_mod_valuation_subring ap p0 p1
  obtain ⟨main_theorem_chain_3_main_implication_chains, _, four_element_fin_vector⟩ := delta_add_mod_valuation_subring ap two_pow_le_ack_three p2
  obtain ⟨hypotheses_implication_chain, _, shifted_cl_index⟩ := delta_neg_mod_valuation_subring ap pow_four_le_two_pow
  obtain ⟨e6_weight_finset, _, main_result_24⟩ := delta_add_mod_valuation_subring ap poly_grade h.p1
  obtain ⟨seven_inverse_in_valuation_subring, _, main_classification_result⟩ := delta_sub_mod_valuation_subring ap (S.base_valuation.map_add_le poly_grade h.p1) h.p2
  rw [← h.tofour_element_configuration.linear_relation] at main_classification_result
  have gb_result : -(neg_u_ratio u 0 * difference_minus_theta_gap E u θ 0 3 + neg_u_ratio u 1 * difference_minus_theta_gap E u θ 1 3 + neg_u_ratio u 2 * difference_minus_theta_gap E u θ 2 3) =
      neg_u_ratio u 0 * (θ 0 - θ 3) + neg_u_ratio u 1 * (θ 1 - θ 3) + neg_u_ratio u 2 * (θ 2 - θ 3) := by
    simp only [difference_minus_theta_gap]; linear_combination -h.tofour_element_configuration.weighted_sum_coefficients_zero
  rw [← Valuation.map_neg, gb_result] at pow_four_le_two_pow
  rw [gb_result] at shifted_cl_index
  rw [residue_map_of_lt_one ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (pow_four_le_two_pow.trans_lt h.two) two_ne_zero))] at complex_expression_le_bound
  have M0 : cross_diff_1_2 E u ≠ 0 := fun z => by simpa [z] using h.gram_determinant_properties hz
  refine ⟨2 * (hypotheses_implication_chain - main_theorem_chain_3_main_implication_chains - main_theorem_chain_2_main_implication_chains - s0 - s1 - s2 - neg_u_ratio u 0 * (e6_weight_finset + seven_inverse_in_valuation_subring)) - (sum_three_permuted_u_equals_one + r1 + r2 + real_inequality_convexity + zmod4_eval_ring_hom), by vr, ?_, ?_⟩
  · have e : neg_u_ratio u 0 * (δ (entries_in_ring_of_integers E u) + eta_minus_eta_plus_delta_shift E u θ η δ 1 3 - eta_minus_eta_plus_delta_shift E u θ η δ 2 3) + neg_u_ratio u 1 * eta_minus_eta_plus_delta_shift E u θ η δ 1 3 +
        neg_u_ratio u 2 * eta_minus_eta_plus_delta_shift E u θ η δ 2 3 + difference_of_coordinate_projections E u 0 3 * δ (neg_u_ratio u 0) + difference_of_coordinate_projections E u 1 3 * δ (neg_u_ratio u 1) + difference_of_coordinate_projections E u 2 3 * δ (neg_u_ratio u 2) =
        2 * (2 * (hypotheses_implication_chain - main_theorem_chain_3_main_implication_chains - main_theorem_chain_2_main_implication_chains - s0 - s1 - s2 - neg_u_ratio u 0 * (e6_weight_finset + seven_inverse_in_valuation_subring)) - (sum_three_permuted_u_equals_one + r1 + r2 + real_inequality_convexity + zmod4_eval_ring_hom)) := by
      have o : ∀ i, difference_of_coordinate_projections E u i 3 = difference_minus_theta_gap E u θ i 3 + (θ i - θ 3) := fun i => by rw [difference_minus_theta_gap]; ring
      simp only [eta_minus_eta_plus_delta_shift, o]
      linear_combination shifted_cl_index - four_element_fin_vector - matrix_divisibility_implies_subspace_preservation - c0 - c1 - s2_computable - neg_u_ratio u 0 * (main_result_24 + main_classification_result + h.cylinder_indicator) - (a0 + a1 + a2 + a3 + a_le_t_minus_invR_times_J_with_Q)
    have idempotent_commutes_with_a : ∀ i, neg_u_ratio u i * finsupp_zmod_p_pow E u θ η δ i = δ (neg_u_ratio u i) - expression_valuation_geometric_conditions_3 E u θ η δ * (cross_diff_1_2 E u)⁻¹ * difference_of_coordinate_projections E u i 3 * neg_u_ratio u i := fun i => by
      have := h.tofour_element_configuration.permuted_u_nonzero i
      rw [finsupp_zmod_p_pow]; field_simp
    have eL : cross_diff_1_2 E u * (neg_u_ratio u 0 * (δ (entries_in_ring_of_integers E u) + eta_minus_eta_plus_delta_shift E u θ η δ 1 3 - eta_minus_eta_plus_delta_shift E u θ η δ 2 3) + neg_u_ratio u 1 * eta_minus_eta_plus_delta_shift E u θ η δ 1 3 +
        neg_u_ratio u 2 * eta_minus_eta_plus_delta_shift E u θ η δ 2 3) = neg_u_ratio u 0 * lambda_squared_times_ratio E u θ η δ - expression_valuation_geometric_conditions_3 E u θ η δ *
        (neg_u_ratio u 0 * difference_of_coordinate_projections E u 0 3 ^ 2 + neg_u_ratio u 1 * difference_of_coordinate_projections E u 1 3 ^ 2 + neg_u_ratio u 2 * difference_of_coordinate_projections E u 2 3 ^ 2) := by
      rw [lambda_squared_times_ratio]
      generalize δ (entries_in_ring_of_integers E u) = dg
      simp only [expression_valuation_geometric_conditions_3, cross_diff_1_2, single_element, entries_in_ring_of_integers, map_add, map_sub]
      linear_combination (difference_of_coordinate_projections E u 1 3 * eta_minus_eta_plus_delta_shift E u θ η δ 2 3 - difference_of_coordinate_projections E u 2 3 * eta_minus_eta_plus_delta_shift E u θ η δ 1 3) * h.tofour_element_configuration.weighted_sum_eval_plus_square_zero +
        (eta_minus_eta_plus_delta_shift E u θ η δ 1 3 * E (difference_of_coordinate_projections E u 2 3) - eta_minus_eta_plus_delta_shift E u θ η δ 2 3 * E (difference_of_coordinate_projections E u 1 3)) * h.tofour_element_configuration.weighted_sum_coefficients_zero
    linear_combination e + difference_of_coordinate_projections E u 0 3 * idempotent_commutes_with_a 0 + difference_of_coordinate_projections E u 1 3 * idempotent_commutes_with_a 1 + difference_of_coordinate_projections E u 2 3 * idempotent_commutes_with_a 2 - (cross_diff_1_2 E u)⁻¹ * eL +
      (neg_u_ratio u 0 * (δ (entries_in_ring_of_integers E u) + eta_minus_eta_plus_delta_shift E u θ η δ 1 3 - eta_minus_eta_plus_delta_shift E u θ η δ 2 3) + neg_u_ratio u 1 * eta_minus_eta_plus_delta_shift E u θ η δ 1 3 +
        neg_u_ratio u 2 * eta_minus_eta_plus_delta_shift E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = C0prime_lower_bound at *
    simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at card_le_two_pow_threshold complex_expression_le_bound ⊢
    c2 (two_eq_zero_in (S := S)), index_three + g23_has_valuation_one + product_le_exponential + card_le_two_pow_threshold + complex_expression_le_bound
omit ap fr hz hs [CharZero F] in
theorem span_single : ∃ z, int_to_zmod_reduction S (θ 0 - θ 3) = int_to_zmod_reduction S (θ 1 - θ 3) + int_to_zmod_reduction S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → int_to_zmod_reduction S (θ i - θ 3) ≠ 0 ∧ int_to_zmod_reduction S (neg_u_ratio u i) = 1 + int_to_zmod_reduction S (θ i - θ 3) * z := by
  obtain ⟨u1, primrec_snd_unpair⟩ := product_space_construction h
  have two := two_eq_zero_in (S := S)
  have n : ∀ i, i ≠ 3 → int_to_zmod_reduction S (θ i - θ 3) ≠ 0 := fun i hi z => ((residue_map_eq_zero_iff_lt_one_valuation_derivation_core (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have permuted_u_nonzero : neg_u_ratio u 0 ∈ S.base_valuation.valuationSubring := (u1 0).le
  have g1 : neg_u_ratio u 1 ∈ S.base_valuation.valuationSubring := (u1 1).le
  have g2 : neg_u_ratio u 2 ∈ S.base_valuation.valuationSubring := (u1 2).le
  have approx_zero_diophantine_approximation_main_3 : difference_of_coordinate_projections E u 0 3 ∈ S.base_valuation.valuationSubring := (primrec_snd_unpair 0 (by decide)).2.1.le
  have one_le_I1 : difference_of_coordinate_projections E u 1 3 ∈ S.base_valuation.valuationSubring := h.g13_has_valuation_one.le
  have three_le_two_pow_I1 : difference_of_coordinate_projections E u 2 3 ∈ S.base_valuation.valuationSubring := h.g23_has_valuation_one.le
  have a0 := congrArg (int_to_zmod_reduction S) h.tofour_element_configuration.sum_three_permuted_u_equals_one
  have a1 := congrArg (int_to_zmod_reduction S) h.tofour_element_configuration.weighted_sum_coefficients_zero
  have a2 := residue_map_sub_valuation_derivation_core (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.sc_nnreal] at a2
  simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at a0 a1
  rw [(primrec_snd_unpair 0 (by decide)).2.2, (primrec_snd_unpair 1 (by decide)).2.2, (primrec_snd_unpair 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, int_to_zmod_reduction S (neg_u_ratio u 1) = 1 + int_to_zmod_reduction S (θ 1 - θ 3) * z :=
    ⟨(int_to_zmod_reduction S (neg_u_ratio u 1) - 1) / int_to_zmod_reduction S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : int_to_zmod_reduction S (neg_u_ratio u 2) = 1 + int_to_zmod_reduction S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + int_to_zmod_reduction S (neg_u_ratio u 0) * a2 + (int_to_zmod_reduction S (θ 1 - θ 3) + int_to_zmod_reduction S (θ 2 - θ 3)) * a0 + int_to_zmod_reduction S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, all_four_holds (P := fun i => i ≠ 3 → int_to_zmod_reduction S (neg_u_ratio u i) = 1 + int_to_zmod_reduction S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem eval_polynomial_in_mv {y : F} {z : eta_inequality_chain_bound S} (e0 : int_to_zmod_reduction S (θ 0 - θ 3) = int_to_zmod_reduction S (θ 1 - θ 3) + int_to_zmod_reduction S (θ 2 - θ 3))
    (int_mv_polynomial_eval : ∀ i, i ≠ 3 → int_to_zmod_reduction S (θ i - θ 3) ≠ 0 ∧ int_to_zmod_reduction S (neg_u_ratio u i) = 1 + int_to_zmod_reduction S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.base_valuation.valuationSubring) (hL : lambda_squared_times_ratio E u θ η δ * y ∈ S.base_valuation.valuationSubring)
    (hA : finsupp_zmod_p_pow E u θ η δ 1 * y ∈ S.base_valuation.valuationSubring) :
    (int_to_zmod_reduction S (θ 1 - θ 3) * int_to_zmod_reduction S (neg_u_ratio u 0) * int_to_zmod_reduction S (lambda_squared_times_ratio E u θ η δ * y) * int_to_zmod_reduction S (cross_diff_1_2 E u)⁻¹) ^ 2 =
      z ^ 2 * ((int_to_zmod_reduction S (θ 0 - θ 3) * int_to_zmod_reduction S (θ 1 - θ 3) * int_to_zmod_reduction S (θ 2 - θ 3)) ^ 2 *
        (int_to_zmod_reduction S (finsupp_zmod_p_pow E u θ η δ 1 * y) ^ 2 + int_to_zmod_reduction S (2 * y) ^ 2 * int_to_zmod_reduction S (q (neg_u_ratio u 1) * (neg_u_ratio u 1)⁻¹ ^ 2))) +
      (int_to_zmod_reduction S (2 * y) * int_to_zmod_reduction S (θ 1 - θ 3)) ^ 2 * (int_to_zmod_reduction S (θ 0 - θ 3) * int_to_zmod_reduction S (θ 1 - θ 3) * int_to_zmod_reduction S (θ 2 - θ 3) *
        (z + int_to_zmod_reduction S (θ 1 - θ 3) * z ^ 2) + (int_to_zmod_reduction S (k 0) * int_to_zmod_reduction S (neg_u_ratio u 0) + int_to_zmod_reduction S (k 1) * int_to_zmod_reduction S (neg_u_ratio u 1) +
          int_to_zmod_reduction S (k 2) * int_to_zmod_reduction S (neg_u_ratio u 2)) ^ 2) := by
  obtain ⟨u1, primrec_snd_unpair⟩ := product_space_construction h
  obtain ⟨r, _, a, b⟩ := main_sum_residue_identity ap fr h hz hs
  obtain ⟨r1, _, a1, g23_has_valuation_one⟩ := cross_product_residue_identity (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, product_le_exponential⟩ := cross_product_residue_identity (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, int_to_zmod_reduction S (q (neg_u_ratio u i)) = int_to_zmod_reduction S (neg_u_ratio u i) ^ 2 * int_to_zmod_reduction S (q (neg_u_ratio u i) * (neg_u_ratio u i)⁻¹ ^ 2) := fun i => by
    have := h.tofour_element_configuration.permuted_u_nonzero i
    rw [← pow_valuation_geometric_conditions (u1 i).le, ← multiplicative_valuation_geometric_conditions (pow_mem (u1 i).le 2) (mul_mem (q_maps_into_valuation_subring fr (u1 i).le) (pow_mem (unit_valuation_inverse_in_subring (u1 i)) 2))]
    congr 1; field_simp
  have permuted_u_nonzero : neg_u_ratio u 0 ∈ S.base_valuation.valuationSubring := (u1 0).le
  have g1 : neg_u_ratio u 1 ∈ S.base_valuation.valuationSubring := (u1 1).le
  have g2 : neg_u_ratio u 2 ∈ S.base_valuation.valuationSubring := (u1 2).le
  have approx_zero_diophantine_approximation_main_3 : difference_of_coordinate_projections E u 0 3 ∈ S.base_valuation.valuationSubring := (primrec_snd_unpair 0 (by decide)).2.1.le
  have one_le_I1 : difference_of_coordinate_projections E u 1 3 ∈ S.base_valuation.valuationSubring := h.g13_has_valuation_one.le
  have three_le_two_pow_I1 : difference_of_coordinate_projections E u 2 3 ∈ S.base_valuation.valuationSubring := h.g23_has_valuation_one.le
  have h_aeval_in_o := unit_valuation_inverse_in_subring (h.gram_determinant_properties hz)
  have c := congrArg (int_to_zmod_reduction S) (show difference_of_coordinate_projections E u 1 3 * neg_u_ratio u 0 * (lambda_squared_times_ratio E u θ η δ * y) * (cross_diff_1_2 E u)⁻¹ =
    2 * y * (difference_of_coordinate_projections E u 1 3 * r - difference_of_coordinate_projections E u 0 3 * neg_u_ratio u 0 * r1 + difference_of_coordinate_projections E u 2 3 * neg_u_ratio u 2 * r2) - finsupp_zmod_p_pow E u θ η δ 1 * y *
      (difference_of_coordinate_projections E u 0 3 ^ 2 * neg_u_ratio u 0 + difference_of_coordinate_projections E u 1 3 ^ 2 * neg_u_ratio u 1 + difference_of_coordinate_projections E u 2 3 ^ 2 * neg_u_ratio u 2) by
    linear_combination y * (difference_of_coordinate_projections E u 1 3 * a - difference_of_coordinate_projections E u 0 3 * neg_u_ratio u 0 * a1 + difference_of_coordinate_projections E u 2 3 * neg_u_ratio u 2 * a2))
  generalize 2 * y = x1, lambda_squared_times_ratio E u θ η δ * y = C0prime_lower_bound, finsupp_zmod_p_pow E u θ η δ 1 * y = n0_cubed_le_n at *
  simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at c
  rw [(primrec_snd_unpair 0 (by decide)).2.2, (primrec_snd_unpair 1 (by decide)).2.2, (primrec_snd_unpair 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(int_mv_polynomial_eval 0 (by decide)).2, (int_mv_polynomial_eval 1 (by decide)).2, (int_mv_polynomial_eval 2 (by decide)).2, e0] at *
  generalize int_to_zmod_reduction S (θ 1 - θ 3) = t1, int_to_zmod_reduction S (θ 2 - θ 3) = t2 at *
  c2 (two_eq_zero_in (S := S)), int_to_zmod_reduction S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * g23_has_valuation_one + (t2 * (1 + t2 * z)) ^ 2 * product_le_exponential)

end bounded_height_framework.valuation_geometric_conditions
