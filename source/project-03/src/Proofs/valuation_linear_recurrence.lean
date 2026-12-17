module
public import Proofs.bounded_degree_representative
public import Proofs.valuation_exponential_condition

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {A : derivation_structure_standard_etale_charts k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem triple_valuation_structure.ne_zero_of_equiv (h : triple_valuation_structure A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [ratio_first_second, e, isAlgebraic_zero]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem dual_valuation_formula_linear_recurrence_and_polynomial_bounds_3 (D : derivation_structure_standard_etale_charts k L) (P : place_type_measure_minkowski_constructions k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem valuation_of_equals_neg_D {D : derivation_structure_standard_etale_charts k L} {s₀ : L} {P : place_type_measure_minkowski_constructions k L} (h : valuation_exponential_condition D s₀ P) :
    P.valuation_log_val s₀ = -D P := by
  rw [place_type_measure_minkowski_constructions.valuation_log_val, h, WithZero.log_exp]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem converse_valuation_implies {D : derivation_structure_standard_etale_charts k L} {s₀ : L} {P : place_type_measure_minkowski_constructions k L} (hs : s₀ ≠ 0)
    (h : P.valuation_log_val s₀ = -D P) : valuation_exponential_condition D s₀ P := by
  rw [valuation_exponential_condition, P.v_as_polynomial_in_V hs, h, neg_neg]

private theorem valuation_of_quotient_power_linear_recurrence_and_polynomial_bounds {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    monomial_weight k (s₁ / s₀ ^ m) = monomial_weight k s₁ - (m : ℤ) • monomial_weight k s₀ := by
  rw [div_eq_mul_inv, p_adic_val_times_p_pow_m h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    valuation_pow_valuation_derivation_degree, neg_smul, sub_eq_add_neg]

theorem valuation_of_ratio_equals_valuation_plus_A {s₀ s₁ : L} (h₀ : s₀ ∈ bounded_element_submodule A) (h₁ : s₁ ∈ bounded_element_submodule A) (h_t0_bound : s₀ ≠ 0) (h_left_ne_zero : s₁ ≠ 0)
    (h_generic : ∀ P, valuation_exponential_condition A s₀ P ∨ valuation_exponential_condition A s₁ P) : (monomial_weight k (s₁ / s₀))⁻ = monomial_weight k s₀ + A := by
  ext P
  have e := valuation_of_quotient_power_linear_recurrence_and_polynomial_bounds (k := k) h_t0_bound h_left_ne_zero 1
  rw [pow_one] at e
  have a := (mem_bounded_iff_valuation_lower_bound h_t0_bound).1 h₀ P
  have b := (mem_bounded_iff_valuation_lower_bound h_left_ne_zero).1 h₁ P
  rw [dual_valuation_formula_linear_recurrence_and_polynomial_bounds_3, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, valuation_of_element,
    valuation_of_element]
  rcases h_generic P with c | c <;> have := valuation_of_equals_neg_D c <;> simp <;> omega

theorem triple_valuation_structure.divisor_identity (h : triple_valuation_structure A s) : (monomial_weight k (ratio_first_second s))⁻ = monomial_weight k (s 0) + A :=
  valuation_of_ratio_equals_valuation_plus_A (h.mem 0) (h.mem 1) h.ne_zero_of_equiv.1 h.ne_zero_of_equiv.2 h.free

theorem triple_valuation_structure.finrank_eq_minpoly_degree (h : triple_valuation_structure A s) : (finrank k⟮ratio_first_second s⟯ L : ℤ) = A.degree := by
  rw [← transcendental_negative_degree h.transcendental, h.divisor_identity, map_add, valuation_degree_zero, zero_add]

theorem triple_valuation_structure.valuation_bound_iff_condition (h : triple_valuation_structure A s) (P : place_type_measure_minkowski_constructions k L) :
    P.1 (ratio_first_second s) ≤ 1 ↔ valuation_exponential_condition A (s 0) P := by
  have e := congrArg (· P) h.divisor_identity
  simp only [dual_valuation_formula_linear_recurrence_and_polynomial_bounds_3, Finsupp.add_apply, valuation_of_element] at e
  rw [← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg]
  constructor
  · intro hx
    exact converse_valuation_implies h.ne_zero_of_equiv.1 (by omega)
  · intro hx
    have := valuation_of_equals_neg_D hx
    omega

theorem triple_valuation_structure.membership_scaled_division (h : triple_valuation_structure A s) (m : ℕ) (w : L) :
    w ∈ bounded_element_submodule ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ bounded_element_submodule ((m : ℤ) • (monomial_weight k (ratio_first_second s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [mem_divisor_module_iff hw, mem_divisor_module_iff (div_ne_zero hw (pow_ne_zero _ h.ne_zero_of_equiv.1)),
    valuation_of_quotient_power_linear_recurrence_and_polynomial_bounds h.ne_zero_of_equiv.1 hw, h.divisor_identity, smul_add]
  abel_nf

theorem triple_valuation_structure.element_in_module_of_valuation (h : triple_valuation_structure A s) : ratio_first_third s ∈ bounded_element_submodule (monomial_weight k (ratio_first_second s))⁻ := by
  simpa [ratio_first_third] using (h.membership_scaled_division 1 (s 2)).1 (by simpa using h.mem 2)

theorem triple_valuation_structure.existence_of_good_polynomial_linear_recurrence_and_polynomial_bounds (h : triple_valuation_structure A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, full_triple_polynomial_structure A s G := by
  have hsep : dual_separation_condition k (ratio_first_second s) := finite_dim_implies_predicate h.transcendental
    h.adjoin_conjugate_ranges_is_top (by rwa [← Int.cast_natCast, h.finrank_eq_minpoly_degree])
  obtain ⟨G, hG, hd⟩ := existence_of_bivariate_polynomial hsep h.adjoin_conjugate_ranges_is_top h.element_in_module_of_valuation
  exact ⟨G, h, hG, hd, hsep⟩

theorem full_triple_polynomial_structure.nat_degree_equals_A_degree (h : full_triple_polynomial_structure A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.half_module.natDegree_eq, h.finrank_eq_minpoly_degree]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem full_triple_polynomial_structure.resultant_nonzero_linear_recurrence_and_polynomial_bounds (h : full_triple_polynomial_structure A s G) : scaled_derivative_evaluation s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.ne_zero_of_equiv.1) (h.half_module.minimal_poly_derivative_nonzero_iff.2 h.coordinate_field_transcendental_separable)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem full_triple_polynomial_structure.resultant_factorization_linear_recurrence_and_polynomial_bounds (h : full_triple_polynomial_structure A s G) :
    scaled_derivative_evaluation s G = s 0 * poly_homogeneous_eval (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.poly_degree_le_2.bounded_poly_derivative.homogeneous_to_aevalAeval h.ne_zero_of_equiv.1, scaled_derivative_evaluation, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.half_module.power_basis_setup_degree_positive]
  rfl

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem power_in_scaled_module {u : L} (hu : u ∈ bounded_element_submodule A) (i : ℕ) : u ^ i ∈ bounded_element_submodule ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using mem_bounded_iff_valuation_bound.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using valuation_set_mul_closed_valuation_derivation_degree ih hu

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem multivariate_eval_in_scaled_module {w u v : L} (hw : w ∈ bounded_element_submodule A) (hu : u ∈ bounded_element_submodule A) (boolean_component_weight : v ∈ bounded_element_submodule A) (d : ℕ)
    (q : k[X][Y]) : poly_homogeneous_eval d q w u v ∈ bounded_element_submodule ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ valuation_set_mul_closed_valuation_derivation_degree (valuation_set_mul_closed_valuation_derivation_degree (power_in_scaled_module hu i) (power_in_scaled_module boolean_component_weight j)) (power_in_scaled_module hw _)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem full_triple_polynomial_structure.resultant_in_scaled_module (h : full_triple_polynomial_structure A s G) :
    scaled_derivative_evaluation s G ∈ bounded_element_submodule ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.half_module.power_basis_setup_degree_positive
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.resultant_factorization_linear_recurrence_and_polynomial_bounds, ← e]
  exact valuation_set_mul_closed_valuation_derivation_degree (h.mem 0) (multivariate_eval_in_scaled_module (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem full_triple_polynomial_structure.valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds (h : full_triple_polynomial_structure A s G) (P : place_type_measure_minkowski_constructions k L) :
    valuation_exponential_condition ((G.natDegree : ℤ) • A) (scaled_derivative_evaluation s G) P ↔ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s) (ratio_first_third s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (ratio_first_second s) (ratio_first_third s) (derivative G)
  have hn := h.half_module.power_basis_setup_degree_positive
  have h0 := h.ne_zero_of_equiv.1
  have hg : gy ≠ 0 := h.half_module.minimal_poly_derivative_nonzero_iff.2 h.coordinate_field_transcendental_separable
  have h_extra_prop : s 0 ^ (n - 1) * gy ∈ bounded_element_submodule (((n - 1 : ℕ) : ℤ) • A) := by
    have := multivariate_eval_in_scaled_module (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.poly_degree_le_2.bounded_poly_derivative.homogeneous_to_aevalAeval h0] at this
  have b₀ := (mem_bounded_iff_valuation_lower_bound h0).1 (h.mem 0) P
  have b₁ := (mem_bounded_iff_valuation_lower_bound (mul_ne_zero (pow_ne_zero _ h0) hg)).1 h_extra_prop P
  have o₁ : P.valuation_log_val (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.valuation_log_val (s 0) + P.valuation_log_val gy := by
    rw [P.valuation_mul_brunn_minkowski_lattice (pow_ne_zero _ h0) hg, ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree]
  have o : P.valuation_log_val (scaled_derivative_evaluation s G) = (n : ℤ) * P.valuation_log_val (s 0) + P.valuation_log_val gy := by
    rw [scaled_derivative_evaluation, P.valuation_mul_brunn_minkowski_lattice (pow_ne_zero _ h0) hg, ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree]
  have hgy : P.1 gy = 1 ↔ P.valuation_log_val gy = 0 := by
    rw [P.v_as_polynomial_in_V hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [valuation_derivative_bound_linear_recurrence_and_polynomial_bounds, h.valuation_bound_iff_condition, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := valuation_of_equals_neg_D hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.valuation_log_val (s 0) = -A P := by nlinarith
    refine ⟨converse_valuation_implies h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine converse_valuation_implies (h.resultant_nonzero_linear_recurrence_and_polynomial_bounds) ?_
    rw [o, valuation_of_equals_neg_D hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem full_triple_polynomial_structure.decomposition_with_polynomial (h : full_triple_polynomial_structure A s G) {m : ℕ} {w : L}
    (hw : w ∈ bounded_element_submodule ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ poly_degree_le (m + G.natDegree - 1) q ∧
      w * poly_homogeneous_eval (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        poly_homogeneous_eval (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.ne_zero_of_equiv.1
  obtain ⟨q, hq, hd, e⟩ := h.half_module.frame_derivative_decomposition h.poly_degree_le_2 h.coordinate_field_transcendental_separable
    ((h.membership_scaled_division m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.poly_degree_le_2.bounded_poly_derivative.homogeneous_to_aevalAeval h0, hd.homogeneous_to_aevalAeval h0, ← ratio_first_second, ← ratio_first_third, ← e,
    Nat.add_sub_assoc h.half_module.power_basis_setup_degree_positive, pow_add]
  field_simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
