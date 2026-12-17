import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem valuation_ratio_inequality_mordell_heights_and_laurent_derivatives {L : Type} [Field L] (O : ValuationSubring L) {x y u c w : L}
    (hy : y ≠ 0) (hu : u ≠ 0)
    (h : O.valuation x * O.valuation u ≤ O.valuation c * O.valuation y) :
    O.valuation (x / y * w) ≤ O.valuation (c * w / u) := by
  have e1 : x / y * w = (x * u) * (w / (y * u)) := by field_simp
  have e2 : c * w / u = (c * y) * (w / (y * u)) := by field_simp
  rw [e1, e2, map_mul, map_mul O.valuation (c * y), map_mul, map_mul]
  exact mul_le_mul_left h _

theorem derivation_vanishes_on_integers {L : Type} [Field L] (D : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : L) = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast D n

theorem main_result_conclusion_i : normal_form_local := by
  intro L _ D O t x y hy0 hy reduction_coordinate_height_dichotomy ht hx
  have weighted_monomial_function : y ^ 2 = (4 * x ^ 2 - 4 * x + 3) * ((t : L) * (x - 1) ^ 2 + x * (x + 2)) *
      ((t : L) * ((x - 1) * (x - 3)) + x ^ 2) := by
    rw [hy]; simp [combined_field_map, map_ofNat]
  set v := O.valuation with frame_derivative_formula
  set q_bracket_bound : L := 4 * x ^ 2 - 4 * x + 3 with integral_valued_implies_bounded_denominator
  set pm_identity : L := (t : L) * (x - 1) ^ 2 + x * (x + 2) with norm_inv_two_rat_le_one
  set ev_negation_identity : L := (t : L) * ((x - 1) * (x - 3)) + x ^ 2 with hq3
  have h_x_ne_zero : x ∈ O := O.mem_of_valuation_le_one _ hx.le
  have t_in_o : (t : L) ∈ O := intCast_mem O t
  have hle : ∀ a ∈ O, v a ≤ 1 := fun a ha => (O.valuation_le_one_iff a).2 ha
  have h23 : v 2 * v 3 = 1 := by
    rw [← map_mul]; norm_num; exact reduction_coordinate_height_dichotomy
  have h_two_pow_bound : v 2 ≤ 1 := hle _ (ofNat_mem O 2)
  have h_val_bound_16 : v 3 ≤ 1 := hle _ (ofNat_mem O 3)
  have h2 : v 2 = 1 := le_antisymm h_two_pow_bound (h23 ▸ mul_le_of_le_one_right' h_val_bound_16)
  have h3 : v 3 = 1 := by rw [h2, one_mul] at h23; exact h23
  have h_contain : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have h_v_eq_one : v q_bracket_bound = 1 := by
    have e : q_bracket_bound = 3 + x * (4 * x - 4) := by rw [integral_valued_implies_bounded_denominator]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h3]
    rw [h3, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _ (by
      exact sub_mem (mul_mem (ofNat_mem O 4) h_x_ne_zero) (ofNat_mem O 4)))) hx
  have kernel_nonzero : ∀ a, y ^ 2 = a → a ≠ 0 := fun a ha h0 => hy0 (by rw [h0] at ha; simpa using ha)
  have h_q2_ne_zero : pm_identity ≠ 0 := fun h0 => kernel_nonzero _ weighted_monomial_function (by rw [h0]; ring)
  have h_negation_ne_zero : ev_negation_identity ≠ 0 := fun h0 => kernel_nonzero _ weighted_monomial_function (by rw [h0]; ring)
  have hyv : v y ^ 2 = v pm_identity * v ev_negation_identity := by
    rw [← map_pow, weighted_monomial_function, map_mul, map_mul, h_v_eq_one, one_mul]
  rcases le_or_gt (v x ^ 2) (v ev_negation_identity) with hA | hB
  ·
    refine ⟨pm_identity, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t) (pow_mem (sub_mem h_contain (one_mem _)) 2))
        (mul_mem h_contain (add_mem h_contain (ofNat_mem _ 2)))
    have hD : D pm_identity = (2 * (t : L) * (x - 1) + 2 * x + 2) * D x := by
      rw [norm_inv_two_rat_le_one]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, derivation_vanishes_on_integers D 2]
      push_cast; ring
    rw [hD]
    apply valuation_ratio_inequality_mordell_heights_and_laurent_derivatives O hy0 h_q2_ne_zero
    have hc : v (2 * (t : L) * (x - 1) + 2 * x + 2) = 1 := by
      have e : 2 * (t : L) * (x - 1) + 2 * x + 2 = 2 + (x * 2 + (t : L) * (2 * (x - 1))) := by
        ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h2]
      rw [h2]
      apply Valuation.map_add_lt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h_two_pow_bound) hx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (mul_mem (ofNat_mem O 2) (sub_mem h_x_ne_zero (one_mem O))))) ht
    rw [hc, one_mul]
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [mul_pow, hyv]
    have h_pm_identity_bound : v pm_identity ≤ 1 := hle _ (add_mem (mul_mem t_in_o (pow_mem (sub_mem h_x_ne_zero (one_mem O)) 2))
      (mul_mem h_x_ne_zero (add_mem h_x_ne_zero (ofNat_mem O 2))))
    calc v x ^ 2 * v pm_identity ^ 2 = v pm_identity * (v x ^ 2 * v pm_identity) := by rw [sq (v pm_identity), mul_left_comm]
      _ ≤ v pm_identity * v ev_negation_identity := mul_le_mul_right (le_trans (mul_le_of_le_one_right' h_pm_identity_bound) hA) _
  ·
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_pow two_ne_zero] at hB; exact not_lt_zero hB
    have hvx : 0 < v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    have hxx : v x ^ 2 < v x := pow_lt_self_of_lt_one₀ hvx hx one_lt_two
    have htx : v (t : L) < v x := by
      by_contra hc'
      have hc : v x ≤ v (t : L) := not_lt.mp hc'
      have hvt : 0 < v (t : L) := lt_of_lt_of_le hvx hc
      have e : ev_negation_identity = 3 * (t : L) + (x ^ 2 + (t : L) * (x * (x - 4))) := by rw [hq3]; ring
      have hs : v (x ^ 2 + (t : L) * (x * (x - 4))) < v (3 * (t : L)) := by
        rw [map_mul, h3, one_mul]
        apply Valuation.map_add_lt
        · rw [map_pow]; exact lt_of_lt_of_le hxx hc
        · rw [map_mul]
          refine lt_of_le_of_lt (mul_le_mul_right (?_ : v (x * (x - 4)) ≤ v x) _)
            (mul_lt_of_lt_one_right hvt hx)
          rw [map_mul]; exact mul_le_of_le_one_right' (hle _ (sub_mem h_x_ne_zero (ofNat_mem O 4)))
      have h_ev_negation : v ev_negation_identity = v (t : L) := by
        rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_mul, h3, one_mul]
      have hlt := lt_of_lt_of_le (lt_trans hB hxx) hc
      rw [← h_ev_negation] at hlt
      exact lt_irrefl _ hlt
    have hc : v (2 * x + (t : L) * (2 * x - 4)) = v x := by
      rw [Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, map_mul, h2, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        (hle _ (sub_mem (mul_mem (ofNat_mem O 2) h_x_ne_zero) (ofNat_mem O 4)))) htx
    have h_v_eq : v pm_identity = v x := by
      have e : pm_identity = 2 * x + (x ^ 2 + (t : L) * (x - 1) ^ 2) := by rw [norm_inv_two_rat_le_one]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, h2, one_mul]
      apply Valuation.map_add_lt
      · rw [map_pow]; exact hxx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (pow_mem (sub_mem h_x_ne_zero (one_mem O)) 2))) htx
    refine ⟨ev_negation_identity, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t)
        (mul_mem (sub_mem h_contain (one_mem _)) (sub_mem h_contain (ofNat_mem _ 3)))) (pow_mem h_contain 2)
    have hD : D ev_negation_identity = (2 * x + (t : L) * (2 * x - 4)) * D x := by
      rw [hq3]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, derivation_vanishes_on_integers D 3]
      push_cast; ring
    rw [hD]
    apply valuation_ratio_inequality_mordell_heights_and_laurent_derivatives O hy0 h_negation_ne_zero
    rw [hc]
    refine mul_le_mul_right ?_ _
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [hyv, h_v_eq, sq]
    exact mul_le_mul_left (le_of_lt (lt_trans hB hxx)) _

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
