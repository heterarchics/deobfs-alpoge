module

public import Proofs.quadratic_field_height_bounds_5
public import Proofs.quadratic_field_height

@[expose] public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Module Real diophantine_approximation_height_bounds valuation_height_bounds_3.mordell_heights_and_laurent_derivatives valuation_height_bounds_3.collinear_cospherical_decomposition

private lemma exists_nonrational_element_in_injective_image {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : bounded_quadratic_roots σ S B) {e : Fin M → K}
    (he : Function.Injective e) (bilinear_form_action_on_e_j : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨bilinear_form_action_on_e_j i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma linear_bound_ratio {h J M T r r' D : ℝ} (hh : 0 ≤ h) (left_kernel_of_one_minus_eps : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have valuation_subring_integral_2 : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ valuation_subring_integral_2 (by norm_num)]
  nlinarith

private lemma scaled_bound_inequality_quadratic_field_height_bounds {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh left_kernel_of_one_minus_eps)]

theorem main_result_30 : sparse_set_implication := by
  intro h_height_bound_31 h_valuation_prop_2 h_sieve_weight h_hypothesis B m t R C hB hm h_eval_eq_10 aux_poly_bound_hyp K _ _ σ S e J hK hS h_card_avoidance he bilinear_form_action_on_e_j
    left_kernel_of_one_minus_eps h_coeff_in_filter
  obtain ⟨P, hP0, hPdeg, hPe, h_coeff_bound_27⟩ :=
    h_height_bound_31 (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) h_coeff_in_filter
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have coroot_commutes_with_other_e : distinct_nonzero_tuple (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, h_extra_36⟩ := aux_poly_bound_hyp K e (σ ∘ e) _ hK he coroot_commutes_with_other_e hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := exists_nonrational_element_in_injective_image hB h_card_avoidance he.1 bilinear_form_action_on_e_j
  have bounded_integral_power_and_root : sum_of_heights_height_bounds_special_sets e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc sum_of_heights_height_bounds_special_sets e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => h_coeff_in_filter a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_aeval_zero_11 : sum_of_heights_height_bounds_special_sets (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [sum_of_heights_height_bounds_special_sets, ht_invariant_under_equiv_quadratic_field_height_bounds] using bounded_integral_power_and_root
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (bilinear_form_action_on_e_j i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, h_shift_degree_eq⟩ :=
    h_sieve_weight K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := ht_nonneg_valuation_height_bounds_5 x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [h_hypothesis K (e i) hK hi, h_coeff_in_filter i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast h_eval_eq_10
  have not_bounded_alg_dep := linear_bound_ratio hhx left_kernel_of_one_minus_eps bounded_integral_power_and_root h_aeval_zero_11 hdisc (Nat.cast_nonneg _) hT
  have aeval_homogeneous_scaling_span_integrality_transcendence : exact_distance_height e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := h_coeff_bound_27 x
    push_cast at hP
    linarith [h_valuation_prop_2 K σ (m ^ 2) e x P hsq hPe hPx]
  have h_scaled_bound_9 := scaled_bound_inequality_quadratic_field_height_bounds (by exact_mod_cast hm) hhx (by linarith) aeval_homogeneous_scaling_span_integrality_transcendence
  push_cast at h_shift_degree_eq not_bounded_alg_dep ⊢
  linarith [Real.log_two_lt_d9]

end valuation_height_bounds_3.quadratic_field_height_bounds
