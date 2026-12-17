import Proofs.valuation_weighted_sum

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace intermediate_energy_bound

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L} [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}
  (k : main_prop_structure) (l : hyperelliptic_data_bundle) (ht : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {M : reduction_problem_data Ω F S} (hM : good_model b.1 M)
include k l ht X hM

theorem valuation_of_product_formula_valuation_product_leading_coefficient {J : Type} (A : Finset J) (G : J → S.dependent_pair_type → F) (m : J → ℤ) (hG : ∀ j, gauss_valuation_nondegeneracy M (G j)) :
    gauss_valuation_nondegeneracy M (∏ j ∈ A, G j ^ m j) ∧ gauss_valuation_on_polynomials M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • gauss_valuation_on_polynomials M (G j) := by
  obtain ⟨m1, double_poly_map⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [valuation_agrees_with k.def_X.valuation_finite_support_3 one_ne_zero, x.height_one_valuation_one k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (double_poly_map _ (hG j)).1 (m j)
    obtain ⟨q_bracket_bound, pm_identity, -⟩ := (double_poly_map _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨q_bracket_bound, by rw [pm_identity, p2, ih.2]⟩

theorem leading_coefficient_of_span (hF : good_tuple_structure_truncated_gauge_approximation) (hG : support_decomposition_property) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : ratio_set_condition Φ s)
    (hΦ : tendsto_cubic_bound M Φ) (x : valuation_subring_data_reduced_basis_valuation Ω F) : lead b.1 x (epsilon_select_normalizing_element M s (M.sp x)) = neg_log (center_subring s x b.1) := by
  obtain ⟨g1, g2, -, -, integer_null_vector_existence_result⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.over_sp_valuation x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [integer_null_vector_existence_result, lead, h1]

end intermediate_energy_bound

theorem intermediate_energy_bound_from_six_hypotheses : inter_implication_h := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.nonempty_frame (Ω := Ω) (F := F)
  have hC := k.def_X
  suffices h : ∀ b : ring_hom_data L t, 0 ≤ E ∧ _ from ⟨(h (k.nonempty_scheme_height_bounds ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, analytic_zeta_polynomial_dependence_result, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := intermediate_energy_bound.valuation_of_product_formula_valuation_product_leading_coefficient k l ht X hM Finset.univ (fun j => epsilon_select_normalizing_element M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, epsilon_select_normalizing_element M (s' j) ^ m j) β = ∏ j, epsilon_select_normalizing_element M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, epsilon_select_normalizing_element M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : valuation_sum_construction Ω s σ = property_closed_under_division Ω σ + gauss_valuation_on_polynomials M (epsilon_select_normalizing_element M s) := by rw [g2, valuation_sum_construction]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ phi_set_membership M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, one_le_Co_choice_cardinality_bounds_2, K_Co_le, n0_pow3_le_no, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, shift_two_2⟩ := (K_Co_le _).1 hmem
  rw [n0_pow3_le_no, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at shift_two_2
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.valuation_ring_membership Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.iff_le_valuation hφ] at this
    rw [hE, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold row_update_pair at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (neg_log (b.1 (x.val (σ / x.frame_K_of_other_place ^ x.to_fin_conversion σ))) - neg_log (center_subring s x b.1))) =
      E.sum fun x j => j * neg_log (b.1 (x.val (σ / epsilon_select_normalizing_element M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← artin_l_frobenius.over_coefficient_identity k l ht X hM g1 hσ.1 (M.over_sp_valuation x)] at h0
    simp only
    rw [← lead_at_zero_exponent _ h0, (lead_is_additive_valuation hC b.1 x).property_closed_under_division hσ.1 (g1.ne _), intermediate_energy_bound.leading_coefficient_of_span k l ht X hM hF hG hs hΦ, lead]
  have e2 : (valuation_sum_construction Ω s σ).sum (fun x j => (j : ℝ) * (neg_log (b.1 (x.val (φ / x.frame_K_of_other_place ^ x.to_fin_conversion φ))) -
      ∑ j, m j * neg_log (center_subring (s' j) x b.1))) = (valuation_sum_construction Ω s σ).sum fun x j => j * neg_log (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← artin_l_frobenius.over_coefficient_identity k l ht X hM p1 hφ (M.over_sp_valuation x)] at h0
      have hA := lead_is_additive_valuation hC b.1 x
      simp only
      rw [← lead_at_zero_exponent _ h0, hA.property_closed_under_division hφ (p1.ne _), hG', hA.finprod_2 _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.map_pow_int ((g' j).1.ne _) (m j)).trans
          (by rw [intermediate_energy_bound.leading_coefficient_of_span k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / gauss_valuation_supremum M (epsilon_select_normalizing_element M s) i = r := fun i => by
    rw [hr i, ← (analytic_zeta_polynomial_dependence_result i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have eval_one_neg_three_sum_twelve : inf_coefficient_bound s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [max_normalized_valuation_ratio, hr', Finset.sup_const Finset.univ_nonempty]
  have eval_one_plus_three_sum_twelve : (∑ j, m j * (neg_low_s Ω (s' j)).degree_2 : ℤ) = ∑ i, gauss_valuation_exponent M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [divisor_data.degree_2]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, ih]
  have eval_zero_neg_poly_eq_t_minus_three_sq : neg_log (b.1 (c b)) * (neg_low_s Ω s).degree_2 ≤ ∑ i, neg_log (M.v i φ / gauss_valuation_supremum M G' i) * gauss_valuation_exponent M (epsilon_select_normalizing_element M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (valuation_antitone_reduced_basis_valuation_2
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (one_le_Co_choice_cardinality_bounds_2 i))) (le_trans ?_ shift_two_2)) (by exact_mod_cast (analytic_zeta_polynomial_dependence_result i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / gauss_valuation_supremum M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, Int.cast_sum]
  linarith

end bounded_height_framework.scheme_height_bounds.Inter
