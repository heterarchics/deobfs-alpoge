import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_log_derivations_valuation

open Polynomial

section
variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω] (O : ValuationSubring Ω)

omit [CharZero Ω] in
theorem aeval_t_in_adjoin_t (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : w ∈ O) (P : K[X]) :
    aeval w P ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c => rw [Polynomial.aeval_monomial]; exact mul_mem (hK c) (pow_mem hw k)

theorem derivation_aeval_stays_integral (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (prod_ne_zero_3 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : w ∈ O) (h_denominator_bound : D w ∈ O) (P : K[X]) :
    D (aeval w P) ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    refine add_mem (mul_mem (hK c) (mul_mem (natCast_mem _ k) (mul_mem (pow_mem hw _) h_denominator_bound)))
      (mul_mem (pow_mem hw k) (prod_ne_zero_3 c))

omit [CharZero Ω] in
theorem phi_val_algebra_map (hK : ∀ a, algebraMap K Ω a ∈ O) {c : K} (hc : c ≠ 0) :
    O.valuation (algebraMap K Ω c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hK c)
  have h2 := (O.valuation_le_one_iff _).2 (hK c⁻¹)
  have h3 : O.valuation (algebraMap K Ω c) * O.valuation (algebraMap K Ω c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = _ := h3.symm
    _ ≤ O.valuation (algebraMap K Ω c) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

omit [CharZero Ω] in
theorem valuation_aeval_unit (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : O.valuation w < 1)
    (q : K[X]) (hq : q.coeff 0 ≠ 0) : O.valuation (aeval w q) = 1 := by
  have h_w_bound : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have e : aeval w q = w * aeval w (divX q) + algebraMap K Ω (q.coeff 0) := by
    have := congrArg (Polynomial.aeval w) (X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this.symm
  rw [e, Valuation.map_add_eq_of_lt_right, phi_val_algebra_map O hK hq]
  rw [phi_val_algebra_map O hK hq, map_mul]
  calc O.valuation w * O.valuation (aeval w (divX q)) ≤ O.valuation w * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O hK h_w_bound _)) _
    _ < 1 := by rw [mul_one]; exact hw

theorem valuation_additive_multiplication (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_log_quotient_rule_cone_log_derivations_valuation (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_additive_power (D : Derivation ℚ Ω Ω) {x : Ω} (hx : x ≠ 0) (k : ℕ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, valuation_additive_multiplication D (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem derivation_unit_valuation_integral (D : Derivation ℚ Ω Ω) {x : Ω} (hx : O.valuation x = 1) (hD : D x ∈ O) :
    D x / x ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, hx, div_one, O.valuation_le_one_iff]
  exact hD

theorem derivation_eval_poly_quotient_in_valuation_ring (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (prod_ne_zero_3 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_denominator_bound : D w ∈ O) (diagonal_neg_x : D w / w ∈ O) (P : K[X]) (hP : aeval w P ≠ 0) :
    D (aeval w P) / aeval w P ∈ O := by
  have h_w_bound : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨q, h_pow_bound_2, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero, X_dvd_iff] at hnd
  rw [map_zero, sub_zero] at h_pow_bound_2
  have integral_valued_implies_bounded_denominator := valuation_aeval_unit O hK hw q hnd
  have zero_character_bounded_denominator : aeval w q ≠ 0 := by
    intro h; rw [h, map_zero] at integral_valued_implies_bounded_denominator; exact zero_ne_one integral_valued_implies_bounded_denominator
  rw [h_pow_bound_2, map_mul, map_pow, Polynomial.aeval_X, valuation_additive_multiplication D (pow_ne_zero _ hw0) zero_character_bounded_denominator, valuation_additive_power D hw0]
  exact add_mem (mul_mem (natCast_mem _ _) diagonal_neg_x)
    (derivation_unit_valuation_integral O D integral_valued_implies_bounded_denominator (derivation_aeval_stays_integral O D hK prod_ne_zero_3 h_w_bound h_denominator_bound q))

theorem derivation_quotient_in_valuation_ring_for_rational_functions (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (prod_ne_zero_3 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_denominator_bound : D w ∈ O) (diagonal_neg_x : D w / w ∈ O) (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) : D x / x ∈ O := by
  by_cases hx : x = 0
  · rw [hx, div_zero]; exact zero_mem _
  obtain ⟨r, s, rfl⟩ := hgen x
  have hr : aeval w r ≠ 0 := fun h => hx (by rw [h, zero_div])
  have hs : aeval w s ≠ 0 := fun h => hx (by rw [h, div_zero])
  rw [derivation_log_quotient_rule_cone_log_derivations_valuation D hr hs]
  exact sub_mem (derivation_eval_poly_quotient_in_valuation_ring O D hK prod_ne_zero_3 hw hw0 h_denominator_bound diagonal_neg_x r hr)
    (derivation_eval_poly_quotient_in_valuation_ring O D hK prod_ne_zero_3 hw hw0 h_denominator_bound diagonal_neg_x s hs)

theorem derivation_unit_valuation_quotient_in_ring (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (prod_ne_zero_3 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (h_w_bound : w ∈ O) (h_denominator_bound : D w ∈ O)
    (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) (hx : O.valuation x = 1) : D x / x ∈ O := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx
  obtain ⟨r, s, hrs⟩ := hgen x
  have hs : aeval w s ≠ 0 := fun h => hx0 (by rw [hrs, h, div_zero])
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  set g := GCDMonoid.gcd r s
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hs0
  have hr' : g * (r / g) = r := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left r s)
  have hs' : g * (s / g) = s := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right r s)
  obtain ⟨A, B, hAB⟩ := isCoprime_div_gcd_div_gcd (p := r) hs0
  set local_term_lattice_bound := aeval w (r / g)
  set S1 := aeval w (s / g)
  have h_approx_bound_10 : aeval w g ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul, h, zero_mul]
  have hS1 : S1 ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul]; simp [S1] at h; simp [h]
  have hxe : x = local_term_lattice_bound / S1 := by
    rw [hrs, ← hr', ← hs', map_mul, map_mul, mul_div_mul_left _ _ h_approx_bound_10]
  have hsum : aeval w A * local_term_lattice_bound + aeval w B * S1 = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
  have valuation_of_eval_bounded_by_one : ∀ P : K[X], O.valuation (aeval w P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O hK h_w_bound P)
  have hRS : O.valuation local_term_lattice_bound = O.valuation S1 := by
    have : local_term_lattice_bound = x * S1 := by rw [hxe, div_mul_cancel₀ _ hS1]
    rw [this, map_mul, hx, one_mul]
  have valuation_eq_one_3 : O.valuation S1 = 1 := by
    refine le_antisymm (valuation_of_eval_bounded_by_one _) (not_lt.1 fun hlt => ?_)
    have h1 : O.valuation (aeval w A * local_term_lattice_bound + aeval w B * S1) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation local_term_lattice_bound := mul_le_mul_left (valuation_of_eval_bounded_by_one A) _
          _ < 1 := by rw [one_mul, hRS]; exact hlt
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation S1 := mul_le_mul_left (valuation_of_eval_bounded_by_one B) _
          _ < 1 := by rw [one_mul]; exact hlt
    rw [hsum, map_one] at h1
    exact lt_irrefl _ h1
  have h_fiber_valuation_one : O.valuation local_term_lattice_bound = 1 := hRS.trans valuation_eq_one_3
  have hR1 : local_term_lattice_bound ≠ 0 := by intro h; rw [h, map_zero] at h_fiber_valuation_one; exact zero_ne_one h_fiber_valuation_one
  rw [hxe, derivation_log_quotient_rule_cone_log_derivations_valuation D hR1 hS1]
  exact sub_mem (derivation_unit_valuation_integral O D h_fiber_valuation_one (derivation_aeval_stays_integral O D hK prod_ne_zero_3 h_w_bound h_denominator_bound _))
    (derivation_unit_valuation_integral O D valuation_eq_one_3 (derivation_aeval_stays_integral O D hK prod_ne_zero_3 h_w_bound h_denominator_bound _))

end

end cone_log_derivations_valuation

theorem cone_log_derivations_valuation : integrality_cone_fundamental_theory := by
  intro n X R O ξ hK hu
  have hu0 : R.u ≠ 0 := fun h => R.free (h ▸ isAlgebraic_zero)
  have prod_ne_zero_3 : ∀ a c, R.D a (algebraMap X.K R.Ω c) ∈ O := by
    intro a c
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [R.euler.2]; exact zero_mem _
    · rw [(R.extend j).2]; exact hK _
  have h_dual_deriv_3 : ∀ a, R.D a R.u = R.u ∨ R.D a R.u = 0 := fun a =>
    Fin.cases (Or.inl R.euler.1) (fun j => Or.inr (R.extend j).1) a
  have hgen : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
      x = Polynomial.aeval R.u r / Polynomial.aeval R.u s := fun x =>
    (IntermediateField.mem_adjoin_simple_iff X.K x).1
      (by rw [R.top]; exact IntermediateField.mem_top)
  have h_p_divides : ∀ a i, R.D a (ξ i) / ξ i ∈ O := by
    intro a i
    rcases lt_trichotomy (O.valuation R.u) 1 with h | h | h
    · have h_u_good : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_mem_o : R.D a R.u ∈ O := by
        rcases h_dual_deriv_3 a with e | e <;> rw [e]
        · exact h_u_good
        · exact zero_mem _
      have hdu : R.D a R.u / R.u ∈ O := by
        rcases h_dual_deriv_3 a with e | e <;> rw [e]
        · rw [div_self hu0]; exact one_mem _
        · rw [zero_div]; exact zero_mem _
      exact cone_log_derivations_valuation.derivation_quotient_in_valuation_ring_for_rational_functions O (R.D a) hK (prod_ne_zero_3 a) h hu0 h_mem_o hdu hgen (ξ i)
    · have h_u_good : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_mem_o : R.D a R.u ∈ O := by
        rcases h_dual_deriv_3 a with e | e <;> rw [e]
        · exact h_u_good
        · exact zero_mem _
      exact cone_log_derivations_valuation.derivation_unit_valuation_quotient_in_ring O (R.D a) hK (prod_ne_zero_3 a) h_u_good h_mem_o hgen (ξ i) (hu h i)
    · have hw : O.valuation R.u⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
      have hw0 : R.u⁻¹ ≠ 0 := inv_ne_zero hu0
      have h_w_bound : R.u⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hw.le
      have h_denominator_bound : R.D a R.u⁻¹ = -R.u⁻¹ ∨ R.D a R.u⁻¹ = 0 := by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        rcases h_dual_deriv_3 a with e | e <;> rw [e]
        · left; field_simp
        · right; simp
      have h_ra_inv_in_o : R.D a R.u⁻¹ ∈ O := by
        rcases h_denominator_bound with e | e <;> rw [e]
        · exact neg_mem h_w_bound
        · exact zero_mem _
      have diagonal_neg_x : R.D a R.u⁻¹ / R.u⁻¹ ∈ O := by
        rcases h_denominator_bound with e | e <;> rw [e]
        · rw [neg_div, div_self hw0]; exact neg_mem (one_mem _)
        · rw [zero_div]; exact zero_mem _
      have htop : IntermediateField.adjoin X.K {R.u⁻¹} = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← R.top, IntermediateField.adjoin_simple_le_iff]
        have := inv_mem (IntermediateField.mem_adjoin_simple_self X.K R.u⁻¹)
        rwa [inv_inv] at this
      have h_ratio_well_def : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
          x = Polynomial.aeval R.u⁻¹ r / Polynomial.aeval R.u⁻¹ s := fun x =>
        (IntermediateField.mem_adjoin_simple_iff X.K x).1
          (by rw [htop]; exact IntermediateField.mem_top)
      exact cone_log_derivations_valuation.derivation_quotient_in_valuation_ring_for_rational_functions O (R.D a) hK (prod_ne_zero_3 a) hw hw0 h_ra_inv_in_o diagonal_neg_x h_ratio_well_def (ξ i)
  unfold multiplicity_limsup
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => ?_) _
  simp only [Matrix.of_apply]
  exact h_p_divides _ _

end bounded_height_framework.height_bound_conjectures_2.Cone
