import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private lemma poly_at_one_is_zero (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuation_of_inverse_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) :
    P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, poly_at_one_is_zero hC P] at h
  omega

private lemma valuation_negation_witt_coefficient_bounds (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) :
    P.to_fin_conversion (-a) = P.to_fin_conversion a := by
  have h1 : P.to_fin_conversion (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma valuation_power_witt_coefficient_bounds (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.to_fin_conversion (z ^ n) = n * P.to_fin_conversion z := by
  induction n with
  | zero => simp [poly_at_one_is_zero hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma valuation_of_sum_dominated (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.to_fin_conversion a < P.to_fin_conversion b) :
    a + b ≠ 0 ∧ P.to_fin_conversion (a + b) = P.to_fin_conversion a := by
  have hnb := valuation_negation_witt_coefficient_bounds hM hC P hb
  have hs : P.upper_tail_sup (P.to_fin_conversion a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra kernel_nonzero
  have hlt : P.to_fin_conversion a + 1 ≤ P.to_fin_conversion (a + b) := by omega
  have hsum : P.upper_tail_sup (P.to_fin_conversion a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma separation_of_distinct_polynomials (hS : independent_valuations) (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {P Q : valuation_subring_data_reduced_basis_valuation k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.to_fin_conversion z ∧ Q.to_fin_conversion z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), valuation_of_inverse_reduced_basis_valuation hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), valuation_of_inverse_reduced_basis_valuation hM hC Q hb]
    omega

private lemma separation_from_finite_set (hS : independent_valuations) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) (T : Finset (valuation_subring_data_reduced_basis_valuation k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.to_fin_conversion u ∧ ∀ Q ∈ T, Q.to_fin_conversion u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.upper_tail_sup 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [valuation_of_inverse_reduced_basis_valuation hM hC P hx'.1]
    omega
  | @insert Q T pair_second_component ih =>
    have wronskian_vanishing_membership : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, h_deriv_approx, h_t_eq_s⟩ := ih wronskian_vanishing_membership
    obtain ⟨z, hz, hPz, hQz⟩ := separation_of_distinct_polynomials hS hM hC hPQ
    by_cases q_in_witt_ideal : Q.to_fin_conversion y < 0
    · refine ⟨y, hy, h_deriv_approx, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact q_in_witt_ideal
      · exact h_t_eq_s Q' hQ'
    push Not at q_in_witt_ideal
    set N := T.sup fun Q' => (-(Q'.to_fin_conversion y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have add_order_eq_n : ∀ Q' : valuation_subring_data_reduced_basis_valuation k F, Q'.to_fin_conversion (z ^ r) = (r : ℤ) * Q'.to_fin_conversion z :=
      fun Q' => valuation_power_witt_coefficient_bounds hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have hr_last_component : Q.to_fin_conversion (z ^ r) < Q.to_fin_conversion y := by
      rw [add_order_eq_n]; nlinarith
    obtain ⟨hu, q_rewrite⟩ := valuation_of_sum_dominated hM hA hC Q hzr hy hr_last_component
    rw [add_comm] at hu q_rewrite
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.upper_tail_sup 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [add_order_eq_n]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [q_rewrite, add_order_eq_n]; nlinarith
    have ih_witness := h_t_eq_s Q' hQ'
    by_cases h_eventually_eq_3 : 0 ≤ Q'.to_fin_conversion z
    · have hlt : Q'.to_fin_conversion y < Q'.to_fin_conversion (z ^ r) := by rw [add_order_eq_n]; nlinarith
      rw [(valuation_of_sum_dominated hM hA hC Q' hy hzr hlt).2]
      exact ih_witness
    · push Not at h_eventually_eq_3
      have hle : (((-(Q'.to_fin_conversion y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.to_fin_conversion y)).toNat) hQ')
      have homogeneous_component_id : -(Q'.to_fin_conversion y) ≤ (((-(Q'.to_fin_conversion y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.to_fin_conversion (z ^ r) < Q'.to_fin_conversion y := by rw [add_order_eq_n]; nlinarith
      have h := (valuation_of_sum_dominated hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, add_order_eq_n]
      nlinarith

theorem main_result_reduced_basis_valuation_3 : five_hypotheses_to_strongly_independent_valuations := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, surj_witness, hT⟩ := separation_from_finite_set hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, surj_witness, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end bounded_height_framework.reduced_basis_valuation
