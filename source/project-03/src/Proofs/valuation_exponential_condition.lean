module
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]

theorem degree_plus_one_identity {D : derivation_structure_standard_etale_charts k L} (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) :
    (bounded_dimension D : ℤ) + genus_2 k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := exists_linear_map_extending_eval (k := k) (F := L)
  have hc := hW.implies_valuation_derivation_degree
  have h_intro_35 : bounded_dimension (W - D) = 0 := by
    rw [bounded_dimension, negative_degree_divisor_is_bot (by rw [map_sub, hc.field_extension_degree.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem valuation_exponential_condition.ne_zero_of_equiv {A : derivation_structure_standard_etale_charts k L} {s : L} {P : place_type_measure_minkowski_constructions k L} (h : valuation_exponential_condition A s P) : s ≠ 0 := by
  rintro rfl
  unfold valuation_exponential_condition at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem relation_iff_eval_eq_neg {A : derivation_structure_standard_etale_charts k L} {s : L} (hs : s ≠ 0) {P : place_type_measure_minkowski_constructions k L} :
    valuation_exponential_condition A s P ↔ P.valuation_log_val s = -A P := by
  rw [valuation_exponential_condition, P.v_as_polynomial_in_V hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem relation_iff_not_in_spectrum {A : derivation_structure_standard_etale_charts k L} {s : L} (hs : s ∈ bounded_element_submodule A) {P : place_type_measure_minkowski_constructions k L} :
    valuation_exponential_condition A s P ↔ s ∉ bounded_element_submodule (A - scaled_base_point P) :=
  ⟨non_membership_from_valuation_equals_exp, valuation_equals_exp_of_membership_split hs⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem valuation_exponential_condition.mul {A B : derivation_structure_standard_etale_charts k L} {s t : L} {P : place_type_measure_minkowski_constructions k L} (h : valuation_exponential_condition A s P) (h' : valuation_exponential_condition B t P) :
    valuation_exponential_condition (A + B) (s * t) P := by
  unfold valuation_exponential_condition at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem valuation_exponential_condition.pow {A : derivation_structure_standard_etale_charts k L} {s : L} {P : place_type_measure_minkowski_constructions k L} (h : valuation_exponential_condition A s P) (m : ℕ) :
    valuation_exponential_condition ((m : ℤ) • A) (s ^ m) P := by
  unfold valuation_exponential_condition at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem finite_complement_of_relation {A : derivation_structure_standard_etale_charts k L} {s : L} (hs : s ∈ bounded_element_submodule A) (h0 : s ≠ 0) :
    ∃ Z : Finset (place_type_measure_minkowski_constructions k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬valuation_exponential_condition A s P := by
  have hE := Finsupp.le_def.1 ((mem_divisor_module_iff h0).1 hs)
  refine ⟨(monomial_weight k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← valuation_degree_zero (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, relation_iff_eval_eq_neg h0, Finsupp.add_apply, valuation_of_element]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem kernel_decomposition_via_covers {D D₁ D₂ : derivation_structure_standard_etale_charts k L} {s s' : L} (hs : s ∈ bounded_element_submodule D₁) (hs' : s' ∈ bounded_element_submodule D₂)
    (h0 : s ≠ 0) (k_nonneg : s' ≠ 0) (h_generic : ∀ P, valuation_exponential_condition D₁ s P ∨ valuation_exponential_condition D₂ s' P)
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    bounded_element_submodule D = (bounded_element_submodule (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (bounded_element_submodule (D - D₂)).map (LinearMap.mulLeft k s') := by
  have total_coeff_degree {E : derivation_structure_standard_etale_charts k L} {t : L} (ht : t ∈ bounded_element_submodule E) (height_of_finite_family_nonneg : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => height_of_finite_family_nonneg (by simpa [negative_degree_divisor_is_bot h] using ht)
  have hle {E : derivation_structure_standard_etale_charts k L} {t : L} (ht : t ∈ bounded_element_submodule E) : (bounded_element_submodule (D - E)).map (LinearMap.mulLeft k t) ≤ bounded_element_submodule D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using valuation_set_mul_closed_valuation_derivation_degree ht hf
  have hrank {E : derivation_structure_standard_etale_charts k L} {t : L} (height_of_finite_family_nonneg : t ≠ 0) :
      finrank k ((bounded_element_submodule (D - E)).map (LinearMap.mulLeft k t)) = valuation_derivation_degree.V.bounded_dimension (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ height_of_finite_family_nonneg) _).finrank_eq.symm
  have hinf : (bounded_element_submodule (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (bounded_element_submodule (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (bounded_element_submodule (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 k_nonneg, mul_comm, hx, mul_comm]
    refine ⟨f' / s, mem_bounded_iff_valuation_bound.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases h_generic P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact mem_bounded_iff_valuation_bound.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact mem_bounded_iff_valuation_bound.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((bounded_element_submodule (D - D₁)).map (LinearMap.mulLeft k s))
    ((bounded_element_submodule (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank k_nonneg] at hsup
  have d₁ := total_coeff_degree hs h0
  have d₂ := total_coeff_degree hs' k_nonneg
  have e := degree_plus_one_identity hD
  simp only [map_sub] at hD
  have e₁ := degree_plus_one_identity (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := degree_plus_one_identity (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := degree_plus_one_identity (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change valuation_derivation_degree.V.bounded_dimension D ≤ _
  change _ ≤ valuation_derivation_degree.V.bounded_dimension _ at hi
  omega

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
