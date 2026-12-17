module
public import Proofs.hasse_derivative_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.V.height_bound_roth_theorem

open Polynomial

namespace derivation_valuation_ideal_2

variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω)

private def derivation_integral_subring : Subring Ω where
  carrier := {y | y ∈ O ∧ D y ∈ O}
  mul_mem' := by
    rintro y z ⟨hy, h_d_eq_eval⟩ ⟨hz, hDz⟩
    refine ⟨mul_mem hy hz, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy hDz) (mul_mem hz h_d_eq_eval)
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' := by
    rintro y z ⟨hy, h_d_eq_eval⟩ ⟨hz, hDz⟩
    exact ⟨add_mem hy hz, by rw [map_add]; exact add_mem h_d_eq_eval hDz⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  neg_mem' := by
    rintro y ⟨hy, h_d_eq_eval⟩
    exact ⟨neg_mem hy, by rw [map_neg]; exact neg_mem h_d_eq_eval⟩

omit [CharZero Ω] in
private lemma valuation_mul_lt_one_of_lt_one_le_one {y z : Ω} (hy : y ∈ O) (hz : O.valuation z < 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff y).mpr hy)) hz

private def derivation_valuation_ideal : Ideal (derivation_integral_subring O D) where
  carrier := {y | O.valuation (y : Ω) < 1 ∧ O.valuation (D y) < 1}
  add_mem' := by
    rintro y z ⟨hy, h_d_eq_eval⟩ ⟨hz, hDz⟩
    refine ⟨?_, ?_⟩
    · simpa using O.valuation.map_add_lt hy hz
    · simpa using O.valuation.map_add_lt h_d_eq_eval hDz
  zero_mem' := by simp
  smul_mem' := by
    rintro ⟨c, hc, hdc_2⟩ ⟨y, hy, h_dual_alg_eq⟩ ⟨hy', h_d_eq_eval⟩
    refine ⟨valuation_mul_lt_one_of_lt_one_le_one O hc hy', ?_⟩
    change O.valuation (D (c * y)) < 1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact O.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_le_one O hc h_d_eq_eval)
      (by rw [mul_comm]; exact valuation_mul_lt_one_of_lt_one_le_one O hdc_2 hy')

private lemma derivation_quotient_rule_derivation_valuation_ideal (y z : Ω) (hz : z ≠ 0) : D (y / z) = y / z * (D y / y - D z / z) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma quotient_in_derivation_subring {ρ d : Ω} (hρ : ρ ≠ 0) (hd : O.valuation d ≤ O.valuation ρ)
    (h_valuation_bound_14 : D ρ / ρ ∈ O) (h_norm_bound_10 : D d / d ∈ O) : d / ρ ∈ derivation_integral_subring O D := by
  have h : d / ρ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hd zero_le
  refine ⟨h, ?_⟩
  rw [derivation_quotient_rule_derivation_valuation_ideal D d ρ hρ]
  exact mul_mem h (sub_mem h_norm_bound_10 h_valuation_bound_14)

private lemma quotient_valuation_lt_one_derivation_valuation_ideal {ρ d : Ω} (hd : O.valuation ρ < O.valuation d)
    (h_valuation_bound_14 : D ρ / ρ ∈ O) (h_norm_bound_10 : D d / d ∈ O) :
    O.valuation (ρ / d) < 1 ∧ O.valuation (D (ρ / d)) < 1 := by
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact not_lt_of_ge zero_le hd
  have h : O.valuation (ρ / d) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd)).mpr hd
  refine ⟨h, ?_⟩
  rw [derivation_quotient_rule_derivation_valuation_ideal D ρ d moller_character_formula, mul_comm]
  exact valuation_mul_lt_one_of_lt_one_le_one O (sub_mem h_valuation_bound_14 h_norm_bound_10) h

private lemma exists_ideal_element_decomposition {n m : ℕ} {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)} {l : Fin n}
    (ha : a ≠ 0) (hρ : ρ ≠ 0) (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ)
    (hcard : U.card = m + 1) (h_valuation_bound_14 : D ρ / ρ ∈ O)
    (rep_zero_witness : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ e ∈ derivation_valuation_ideal O D, (e : Ω) = hasse_derivative_evaluation a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) -
      ∑ k ∈ U, (x l - x k) / ρ := by
  have hlt : ∀ k ∈ Uᶜ, O.valuation ρ < O.valuation (x l - x k) := fun k hk =>
    lt_of_not_ge fun h => Finset.mem_compl.mp hk ((hU k).mpr h)
  have kernel_nonzero : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have h' := hlt k hk
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le h'
  have hu : ∀ k ∈ U, (x l - x k) / ρ ∈ derivation_integral_subring O D := fun k hk =>
    quotient_in_derivation_subring O D hρ ((hU k).mp hk) h_valuation_bound_14 (rep_zero_witness k)
  have hw : ∀ k ∈ Uᶜ, O.valuation (ρ / (x l - x k)) < 1 ∧
      O.valuation (D (ρ / (x l - x k))) < 1 := fun k hk =>
    quotient_valuation_lt_one_derivation_valuation_ideal O D (hlt k hk) h_valuation_bound_14 (rep_zero_witness k)
  have h_partial_choice : ∀ k ∈ Uᶜ, ρ / (x l - x k) ∈ derivation_integral_subring O D := fun k hk =>
    ⟨(O.valuation_le_one_iff _).mp (hw k hk).1.le, (O.valuation_le_one_iff _).mp (hw k hk).2.le⟩
  let A : (derivation_integral_subring O D)[X] := ∏ k ∈ U.attach, (X + C ⟨_, hu k k.2⟩)
  let B : (derivation_integral_subring O D)[X] := ∏ k ∈ Uᶜ.attach, (1 + C ⟨_, h_partial_choice k k.2⟩ * X)
  have hB : B - 1 ∈ Ideal.map (C : derivation_integral_subring O D →+* (derivation_integral_subring O D)[X])
      (derivation_valuation_ideal O D) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    simp only [B, map_prod, map_add, map_one]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ?_, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (show (⟨_, h_partial_choice k k.2⟩ : derivation_integral_subring O D) ∈ derivation_valuation_ideal O D from hw k k.2))
  have hcoeff : (A * (B - 1)).coeff m ∈ derivation_valuation_ideal O D :=
    Ideal.mem_map_C_iff.mp (Ideal.mul_mem_left _ A hB) m
  refine ⟨_, hcoeff, ?_⟩
  set diophantine_approximation_property_diophantine_inductive_bounds : Polynomial Ω := ∏ k ∈ U, (X + C ((x l - x k) / ρ)) with shift_span_pair_third
  set PB : Polynomial Ω := ∏ k ∈ Uᶜ, (1 + C (ρ / (x l - x k)) * X) with theta_in_nonunits
  have map_proportional : A.map (derivation_integral_subring O D).subtype = diophantine_approximation_property_diophantine_inductive_bounds := by
    simp only [A, Polynomial.map_prod, Polynomial.map_add, map_X, map_C]
    exact Finset.prod_attach U (fun k => X + C ((x l - x k) / ρ))
  have h_map_eq_pb : B.map (derivation_integral_subring O D).subtype = PB := by
    simp only [B, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      Polynomial.map_one]
    exact Finset.prod_attach Uᶜ (fun k => 1 + C (ρ / (x l - x k)) * X)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ((A * (B - 1)).coeff m : Ω) = (diophantine_approximation_property_diophantine_inductive_bounds * PB).coeff m - diophantine_approximation_property_diophantine_inductive_bounds.coeff m := by
    have h := Polynomial.coeff_map (derivation_integral_subring O D).subtype (p := A * (B - 1)) m
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_proportional, h_map_eq_pb, mul_sub,
      mul_one, coeff_sub] at h
    exact h.symm
  have hA : diophantine_approximation_property_diophantine_inductive_bounds.coeff m = ∑ k ∈ U, (x l - x k) / ρ := by
    rw [shift_span_pair_third, Finset.prod_X_add_C_coeff _ _ (by rw [hcard]; omega), hcard,
      Nat.add_sub_cancel_left, Finset.powersetCard_one, Finset.sum_map]
    simp
  have H_product_rule : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.mpr kernel_nonzero
  have hQ : ((monic_polynomial_from_roots a x).comp (X + C (x l))).comp (C ρ * X) =
      C (a * ρ ^ (m + 1) * ∏ k ∈ Uᶜ, (x l - x k)) * (diophantine_approximation_property_diophantine_inductive_bounds * PB) := by
    have h1 : ((monic_polynomial_from_roots a x).comp (X + C (x l))).comp (C ρ * X) =
        C a * ∏ k, (C ρ * X + C (x l - x k)) := by
      simp only [monic_polynomial_from_roots, mul_comp, prod_comp, sub_comp, add_comp, X_comp, C_comp]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [C_sub]
      ring
    have h2 : ∏ k ∈ U, (C ρ * X + C (x l - x k)) = C (ρ ^ (m + 1)) * diophantine_approximation_property_diophantine_inductive_bounds := by
      rw [shift_span_pair_third, C_pow, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hρ]
    have h3 : ∏ k ∈ Uᶜ, (C ρ * X + C (x l - x k)) = C (∏ k ∈ Uᶜ, (x l - x k)) * PB := by
      rw [theta_in_nonunits, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (kernel_nonzero k hk)]
      ring
    rw [h1, ← Finset.prod_mul_prod_compl U, h2, h3, C_mul, C_mul]
    ring
  have hP : (diophantine_approximation_property_diophantine_inductive_bounds * PB).coeff m = hasse_derivative_evaluation a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) := by
    have h := congrArg (fun p => p.coeff m) hQ
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h
    rw [← taylor_apply, taylor_coeff] at h
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero ha hρ) H_product_rule)]
    apply mul_right_cancel₀ (pow_ne_zero m hρ)
    rw [hasse_derivative_evaluation, h]
    ring
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hP, hA]

end derivation_valuation_ideal_2

open derivation_valuation_ideal_2 in
theorem hasse_derivative_valuation_bound_main : derivation_valuation_ideal_2 := by
  intro Ω _ _ O n m a ρ x U l ha hρ hU hcard η
  refine ⟨?_, fun D h_valuation_bound_14 rep_zero_witness => ?_⟩
  · obtain ⟨e, he, hη⟩ := exists_ideal_element_decomposition O 0 ha hρ hU hcard (by simp) (by simp)
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.1
  · obtain ⟨e, he, hη⟩ := exists_ideal_element_decomposition O D ha hρ hU hcard h_valuation_bound_14 rep_zero_witness
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.2

end bounded_height_framework_2.V.height_bound_roth_theorem
