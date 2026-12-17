module
public import Proofs.separable_char_p_valuation
public import Proofs.valuation_exponential_condition

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def bounded_lift_subalgebra (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : place_type_measure_minkowski_constructions k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem valuation_unit_ball_membership {t f : L} : f ∈ bounded_lift_subalgebra k t ↔ ∀ P : place_type_measure_minkowski_constructions k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L]

theorem inverse_valuation_formula (t : L) (P : place_type_measure_minkowski_constructions k L) : (monomial_weight k t)⁻ P = max (-P.valuation_log_val t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, valuation_of_element]
  rfl

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem valuation_inv_brunn_minkowski_lattice {t : L} (P : place_type_measure_minkowski_constructions k L) : P.valuation_log_val t⁻¹ = -P.valuation_log_val t := by
  rw [← zpow_neg_one, P.valuation_pow_additive_valuation_derivation_degree]
  ring

private theorem integer_max_inequality (m : ℕ) (a b : ℤ) :
    -(m * max (-a) 0) ≤ b ↔ (0 ≤ a → 0 ≤ b) ∧ (0 ≤ -a → 0 ≤ b - m * a) := by
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right (by omega)]
    constructor
    · intro H
      refine ⟨fun _ => by linarith, fun h' => ?_⟩
      obtain rfl : a = 0 := by omega
      linarith
    · intro H
      have := H.1 h
      linarith
  · rw [max_eq_left (by omega)]
    constructor
    · intro H
      exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith⟩
    · intro H
      have := H.2 (by omega)
      linarith

theorem existence_bounded_function_valuation {D : derivation_structure_standard_etale_charts k L} (hD : 2 * (genus_2 k L : ℤ) ≤ D.degree) (S : Finset (place_type_measure_minkowski_constructions k L)) :
    ∃ f ∈ bounded_element_submodule D, f ≠ 0 ∧ ∀ P ∈ S, P.valuation_log_val f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (place_type_measure_minkowski_constructions k L))
  have h_annulus_bound (P : place_type_measure_minkowski_constructions k L) : ¬bounded_element_submodule D ≤ bounded_element_submodule (D - scaled_base_point P) := fun hle => by
    have e := degree_plus_one_identity (D := D) (by omega)
    have e' := degree_plus_one_identity (D := D - scaled_base_point P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : bounded_dimension D ≤ bounded_dimension (D - scaled_base_point P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := exists_element_matching_finite_valuations le_rfl (insert P₀ S) fun P _ => h_annulus_bound P
  refine ⟨f, hf, fun h => ?_, fun P hP => valuation_component_from_exp_value (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem transcendental_valuation_degree_positive {t : L} (ht : Transcendental k t) : 0 < (monomial_weight k t)⁻.degree := by
  have := transcendental_finite_dimensional_valuation_derivation_degree ht
  rw [transcendental_negative_degree ht]
  exact_mod_cast Module.finrank_pos

theorem inverse_valuation_zero_iff {t : L} {P : place_type_measure_minkowski_constructions k L} : (monomial_weight k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [inverse_valuation_formula, max_eq_right_iff, neg_nonpos, P.valuation_le_one_implies_int_val_nonneg]

theorem element_in_own_valuation_ball (t : L) : t ∈ bounded_element_submodule (monomial_weight k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (mem_divisor_module_iff t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (monomial_weight k t))]
  exact posPart_nonneg _

theorem unit_ball_as_eventual_rr_space {t f : L} :
    f ∈ bounded_lift_subalgebra k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ bounded_element_submodule (m • (monomial_weight k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (monomial_weight k t)⁻.support, (-P.valuation_log_val f).toNat, fun m hm => (mem_bounded_iff_valuation_lower_bound pair_zero_eq_encode_decode_state).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, inverse_valuation_formula]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.valuation_le_one_implies_int_val_nonneg f).2 (hf P hP)
      have h2 := (P.valuation_le_one_implies_int_val_nonneg t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (monomial_weight k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, inverse_valuation_zero_iff]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : place_type_measure_minkowski_constructions k L => (-P.valuation_log_val f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.valuation_log_val t < 0 := not_le.1 fun h => hP ((P.valuation_le_one_implies_int_val_nonneg t).1 h)
      have h3 : ((-P.valuation_log_val f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.valuation_log_val f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := mem_bounded_iff_valuation_bound.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, inverse_valuation_zero_iff.2 hP, smul_zero, WithZero.exp_zero] at this

theorem rr_space_membership_characterization {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ bounded_element_submodule (m • (monomial_weight k t)⁻) ↔ f ∈ bounded_lift_subalgebra k t ∧ f * t⁻¹ ^ m ∈ bounded_lift_subalgebra k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have add_order_eq_n (P : place_type_measure_minkowski_constructions k L) : P.valuation_log_val (f * t⁻¹ ^ m) = P.valuation_log_val f - m * P.valuation_log_val t := by
    rw [P.valuation_mul_brunn_minkowski_lattice pair_zero_eq_encode_decode_state hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.valuation_pow_additive_valuation_derivation_degree]
    ring
  simp only [mem_bounded_iff_valuation_lower_bound pair_zero_eq_encode_decode_state, valuation_unit_ball_membership, ← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, valuation_inv_brunn_minkowski_lattice, add_order_eq_n, Finsupp.smul_apply,
    nsmul_eq_mul, inverse_valuation_formula, ← forall_and]
  exact forall_congr' fun P => integer_max_inequality m _ _

theorem approximation_with_prescribed_valuation {t : L} (ht : Transcendental k t) {Q : place_type_measure_minkowski_constructions k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (place_type_measure_minkowski_constructions k L), ∃ b ∈ bounded_element_submodule (m • (monomial_weight k t)⁻), b ≠ 0 ∧ Q.valuation_log_val b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.valuation_log_val b = -(m • (monomial_weight k t)⁻) Q' := by
  classical
  refine ⟨2 * genus_2 k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (monomial_weight k t)⁻.degree := transcendental_valuation_degree_positive ht
  have h_log_height_nonneg_2 : (monomial_weight k t)⁻ Q = 0 := inverse_valuation_zero_iff.2 hQ
  have hm' : 2 * (genus_2 k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, pair_zero_eq_encode_decode_state, hS⟩ := existence_bounded_function_valuation (D := m • (monomial_weight k t)⁻ - scaled_base_point Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, valuation_set_monotone_valuation_derivation_degree (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, pair_zero_eq_encode_decode_state, ?_,
    fun Q' hQ' kernel_nonzero => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, h_log_height_nonneg_2, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne kernel_nonzero,
      sub_zero]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
