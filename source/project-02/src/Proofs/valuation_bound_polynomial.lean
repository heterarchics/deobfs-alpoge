module
public import Proofs.core_extension_construction
public import Proofs.pair_data_pivot_conditions

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds (Q : place_type_measure_minkowski_constructions k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem valuation_power_inequality_linear_recurrence_and_polynomial_bounds {Q : place_type_measure_minkowski_constructions k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem valuation_inverse_lt_one_valuation_size_multiplicative {Q : place_type_measure_minkowski_constructions k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem valuation_root_of_unity_condition (Q : place_type_measure_minkowski_constructions k K) {n : ℕ} {f : ℕ → K} {t : K}
    (bilinear_form_neg_left : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (rational_in_zmultiples_implies_zero : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := valuation_inverse_lt_one_valuation_size_multiplicative hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, bilinear_form_neg_left, one_mul, ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have h_valuation_bound_8 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((valuation_power_inequality_linear_recurrence_and_polynomial_bounds hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at h_valuation_bound_8
    exact lt_irrefl _ h_valuation_bound_8
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have e : f 0 = -∑ j ∈ Finset.range n, f (j + 1) * t ^ (j + 1) := by
    rw [Finset.sum_range_succ'] at ht
    simp only [pow_zero, mul_one] at ht
    linear_combination ht
  have h0 : Q.1 (f 0) < 1 := by
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hf (j + 1) (by omega))).trans_lt
      ((valuation_power_inequality_linear_recurrence_and_polynomial_bounds hle (by omega)).trans_lt hlt)
  rw [rational_in_zmultiples_implies_zero] at h0
  exact lt_irrefl _ h0

private theorem homogeneous_polynomial_rescaling {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
    (h : ∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j = 0 := by
  have e : ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j =
      (∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j)) / (u * W) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Nat.add_sub_cancel_left, div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hW) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hW)))
        (pow_ne_zero _ (mul_ne_zero hu hW))]
    ring
  rw [e, h, zero_div]

private theorem abs_val_sub_leading_coeff_lt_one (Q : place_type_measure_minkowski_constructions k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := valuation_inverse_lt_one_valuation_size_multiplicative hx
  have e : aeval x p / x ^ d - algebraMap k K (p.coeff d) =
      ∑ i ∈ Finset.range d, algebraMap k K (p.coeff i) * x⁻¹ ^ (d - i) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_div, Finset.sum_div]
    simp only [Algebra.smul_def]
    rw [mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hm, show i + m + 1 - i = m + 1 by omega, inv_pow, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)]
    ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi' => ?_
  have := Finset.mem_range.1 hi'
  rw [map_mul]
  exact (mul_le_of_le_one_left' (valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds Q _)).trans_lt
    ((valuation_power_inequality_linear_recurrence_and_polynomial_bounds hi.le (by omega)).trans_lt hi)

private theorem abs_val_normalized_poly_le_one (Q : place_type_measure_minkowski_constructions k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (abs_val_sub_leading_coeff_lt_one Q hx hp).le (valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds Q _)

private theorem abs_val_normalized_poly_eq_one (Q : place_type_measure_minkowski_constructions k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (abs_val_sub_leading_coeff_lt_one Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev coefficient_data.triple_from_core_gamma_section {s : graph_data_with_weight_condition} {k : Type} [Field k] [IsAlgClosed k] (b : coefficient_data s k)
    (C : core_extension_data b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.triple_section_aeval_ratio C.ξ C.υ (hyperbolic_graph_data.eqn_poly b.core) (hyperbolic_graph_data.num_poly_base b.core) c

private theorem degree_strictly_positive (s : graph_data_with_weight_condition) : 0 < s.σ.degree_param_map_ring_hom_group := by
  have := s.σ.two_le
  unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
  omega

variable {s : graph_data_with_weight_condition} {k : Type} [Field k] [IsAlgClosed k] {b : coefficient_data s k} {P : pair_data_linear_recurrence_and_polynomial_bounds k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.validity_conditions_ring_homomorphism_compatibility b A B e) (C : core_extension_data b.core)

private theorem aeval_proportional_to_triple (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.index_zero_index_type_constructors_3 A (s.σ.s c j)) = b.triple_from_core_gamma_section C c j * lam := by
  have hpc := C.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step
  have hD : dual_derivation k C.ξ (b.group_element_eval C A) ≠ 0 := (tangent_vector_iff_differential_nonzero (b.implies_integrality C)).1 (hpc.separating_polynomial_def A)
  have hg := b.derivative_nonzero_ring_homomorphism_compatibility C A
  refine ⟨aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (derivative (b.eqn_poly A)) ^ (4 * s.σ.degree_param_map_ring_hom_group) /
    dual_derivation k C.ξ (b.group_element_eval C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have frame_derivative_formula := C.core_implies_main_property_map_ring_hom_group.value A (s.σ.s c j)
  simp only [hyperbolic_graph_data.section_aeval_ratio, s.σ.weight_eq_four] at frame_derivative_formula
  have e : b.triple_from_core_gamma_section C c j = s.σ.evaluate_polynomial_at_point C.ξ C.υ (hyperbolic_graph_data.eqn_poly b.core) (hyperbolic_graph_data.num_poly_base b.core) A 4
      (b.index_zero_index_type_constructors_3 A (s.σ.s c j)) := frame_derivative_formula
  rw [e, hyperbolic_graph_data.evaluate_polynomial_at_point, aeval_ratio_derivative_power]
  field_simp

private theorem witt_vector_condition_transfer {Q : place_type_measure_minkowski_constructions k C.K} {z : C.K} (hz : valuation_exponential_condition (((4 : ℕ) : ℤ) • finsupp_valuation k C.ξ) z Q)
    (frame_derivative_formula : Q.1 (scaled_derivative_evaluation (b.triple_from_core_gamma_section C B) (b.eqn_poly B)) = Q.1 z ^ s.σ.degree_param_map_ring_hom_group) :
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (b.group_element_eval C B) (b.second_group_element_eval C B) (b.eqn_poly B) Q := by
  refine ((C.core_implies_main_property_map_ring_hom_group.local_deriv_bound B).valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds Q).1 ?_
  unfold valuation_exponential_condition at hz ⊢
  rw [frame_derivative_formula, hz, C.core_implies_main_property_map_ring_hom_group.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.characteristic_polynomial_sum_vanishes {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.degree_param_map_ring_hom_group + 1), aeval (b.group_element_eval C A) (P.χ.coeff j) / (w ^ s.σ.degree_param_map_ring_hom_group) ^ (s.σ.degree_param_map_ring_hom_group - j) *
      (scaled_derivative_evaluation (b.triple_from_core_gamma_section C B) (b.eqn_poly B) / (b.triple_from_core_gamma_section C A 0 * w) ^ s.σ.degree_param_map_ring_hom_group) ^ j = 0 := by
  obtain ⟨lam, is_homogeneous_2, complex_sign_to_zmod2⟩ := aeval_proportional_to_triple C A
  have hpc := C.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step
  have hp := b.root_multiplicity_condition_ring_homomorphism_compatibility C A
  have hB0 : b.triple_from_core_gamma_section C B 0 ≠ 0 := (C.core_implies_main_property_map_ring_hom_group.local_deriv_bound B).map_ne_zero_2.1
  have h_poly_coeff_nonneg : b.triple_from_core_gamma_section C A 0 ≠ 0 := (C.core_implies_main_property_map_ring_hom_group.local_deriv_bound A).map_ne_zero_2.1
  have hu : b.group_element_eval C B * aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 0)) =
      aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 1)) := by
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2]
    change b.triple_from_core_gamma_section C B 1 / b.triple_from_core_gamma_section C B 0 * _ = _
    field_simp
  have frame_derivative_formula : b.second_group_element_eval C B * aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 0)) =
      aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 2)) := by
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2]
    change b.triple_from_core_gamma_section C B 2 / b.triple_from_core_gamma_section C B 0 * _ = _
    field_simp
  have every_mv_polynomial_is_bounded : aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (s.σ.aux_poly b.eqn_poly (b.index_zero_index_type_constructors_3 A) B) =
      aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 0)) ^ (s.σ.degree_param_map_ring_hom_group - 1) *
        aevalAeval (b.group_element_eval C B) (b.second_group_element_eval C B) (derivative (b.eqn_poly B)) :=
    hyperbolic_graph_data.eval_sigma_transform hu frame_derivative_formula (hpc.poly_degree_le_2 B).bounded_complexity_derivative
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.eqn_poly A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, every_mv_polynomial_is_bounded, complex_sign_to_zmod2, pow_mul] at e0
  have e1 := homogeneous_polynomial_rescaling (W := w ^ s.σ.degree_param_map_ring_hom_group) (pow_ne_zero _ (mul_ne_zero h_poly_coeff_nonneg is_homogeneous_2)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.degree_param_map_ring_hom_group + 1), aeval (b.group_element_eval C A) (P.χ.coeff j) /
    (w ^ s.σ.degree_param_map_ring_hom_group) ^ (s.σ.degree_param_map_ring_hom_group - j) * t ^ j) ?_).trans e1
  rw [scaled_derivative_evaluation, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.degree_param_map_ring_hom_group = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (degree_strictly_positive s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.valuation_leading_coeff_implies_witt_vector {Q : place_type_measure_minkowski_constructions k C.K} (hx : Q.1 (b.group_element_eval C A) ≤ 1)
    (hn : Q.1 (aeval (b.group_element_eval C A) P.n) = 1) : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (b.group_element_eval C A) (b.second_group_element_eval C A) (b.eqn_poly A) Q := by
  have hp := b.root_multiplicity_condition_ring_homomorphism_compatibility C A
  have hy : Q.1 (b.second_group_element_eval C A) ≤ 1 := valuation_y_bound_from_monic_poly Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (b.eqn_poly A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (valuation_le_one_on_aevalAeval Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) (derivative (b.eqn_poly A)) ^ s.σ.degree_param_map_ring_hom_group *
      aevalAeval (b.group_element_eval C A) (b.second_group_element_eval C A) P.poly_ring_2) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (valuation_le_one_on_aevalAeval Q hx hy _)).trans_lt
      ((valuation_power_inequality_linear_recurrence_and_polynomial_bounds hlt.le (degree_strictly_positive s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.negation_implies_witt_vector_B (he : 0 < e) {Q : place_type_measure_minkowski_constructions k C.K}
    (hQ : ¬(Q.1 (b.group_element_eval C A) ≤ 1 ∧ Q.1 (aeval (b.group_element_eval C A) P.n) = 1)) :
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (b.group_element_eval C B) (b.second_group_element_eval C B) (b.eqn_poly B) Q := by
  have hA := C.core_implies_main_property_map_ring_hom_group.local_deriv_bound A
  have h_poly_coeff_nonneg : b.triple_from_core_gamma_section C A 0 ≠ 0 := hA.map_ne_zero_2.1
  have bilinear_form_neg_left : aeval (b.group_element_eval C A) (P.χ.coeff s.σ.degree_param_map_ring_hom_group) = 1 := by rw [h.coeff_one_degree_le_3.1, map_one]
  by_cases hx : Q.1 (b.group_element_eval C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.group_element_eval C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using valuation_le_one_on_aevalAeval Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.group_element_eval C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.bezout_identity_polynomial
    have e1 := congrArg (aeval (b.group_element_eval C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.group_element_eval C A) P.a * aeval (b.group_element_eval C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have h_prime_contains : Q.1 (aeval (b.group_element_eval C A) P.def_pushforward_compose_group) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.group_element_eval C A) P.def_pushforward_compose_group ^ e) * Q.1 (aeval (b.group_element_eval C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((valuation_power_inequality_linear_recurrence_and_polynomial_bounds hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.group_element_eval C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [pair_data_linear_recurrence_and_polynomial_bounds.def_pushforward_compose_group, map_mul, aeval_C, map_mul] at h_prime_contains
      have h2 := (mul_le_of_le_one_left' (valuation_bounded_on_base_field_linear_recurrence_and_polynomial_bounds Q P.lcInv)).trans_lt hlt
      rw [h_prime_contains] at h2
      exact lt_irrefl _ h2
    have bounded_integral_power_and_root := valuation_root_of_unity_condition Q
      (f := fun j => aeval (b.group_element_eval C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.degree_param_map_ring_hom_group) ^ (s.σ.degree_param_map_ring_hom_group - j))
      (by simp [bilinear_form_neg_left]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.characteristic_polynomial_sum_vanishes C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 h_poly_coeff_nonneg))] at bounded_integral_power_and_root
    exact witt_vector_condition_transfer C ((hA.valuation_bound_iff_condition Q).1 hx) bounded_integral_power_and_root
  · have hx1 : 1 < Q.1 (b.group_element_eval C A) := lt_of_not_ge hx
    have hx0 : b.group_element_eval C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : valuation_exponential_condition (((4 : ℕ) : ℤ) • finsupp_valuation k C.ξ) (b.triple_from_core_gamma_section C A 0 * b.group_element_eval C A) Q := by
      have e2 : b.triple_from_core_gamma_section C A 0 * b.group_element_eval C A = b.triple_from_core_gamma_section C A 1 := by
        change _ * (b.triple_from_core_gamma_section C A 1 / b.triple_from_core_gamma_section C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.valuation_bound_iff_condition Q).2 h0)
    have h_deg : ∀ j ≤ s.σ.degree_param_map_ring_hom_group, Q.1 (aeval (b.group_element_eval C A) (P.χ.coeff j) /
        (b.group_element_eval C A ^ s.σ.degree_param_map_ring_hom_group) ^ (s.σ.degree_param_map_ring_hom_group - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.degree_param_map_ring_hom_group]
      exact abs_val_normalized_poly_le_one Q hx1 (h.coeff_degree_bound j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) = 1 := by
      have h2 := h.discriminant_of_polynomial.1
      rwa [pair_data_linear_recurrence_and_polynomial_bounds.def_pushforward_compose_group, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.group_element_eval C A) (P.χ.coeff 0) /
        (b.group_element_eval C A ^ s.σ.degree_param_map_ring_hom_group) ^ (s.σ.degree_param_map_ring_hom_group - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact abs_val_normalized_poly_eq_one Q hx1 ((h.coeff_degree_bound 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have bounded_integral_power_and_root := valuation_root_of_unity_condition Q
      (f := fun j => aeval (b.group_element_eval C A) (P.χ.coeff j) / (b.group_element_eval C A ^ s.σ.degree_param_map_ring_hom_group) ^ (s.σ.degree_param_map_ring_hom_group - j))
      (by simp [bilinear_form_neg_left]) h_deg h0 (h.characteristic_polynomial_sum_vanishes C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero h_poly_coeff_nonneg hx0)))] at bounded_integral_power_and_root
    exact witt_vector_condition_transfer C hs1 bounded_integral_power_and_root

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
