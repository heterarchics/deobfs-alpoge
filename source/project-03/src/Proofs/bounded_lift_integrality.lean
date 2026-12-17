module
public import Proofs.holomorphic_coord_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p]

namespace perfect_ring_data
variable (M : perfect_ring_data p k K A) (E : α → A) (P : place_type_measure_minkowski_constructions k K)

omit [CharP K p] in
def has_bounded_lift (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.is_integral_over_adjoin E P φ → P.1 (φ.digit_value u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem lift_one_is_zero (φ : M.Lift) : φ.digit_value 1 = 0 := by
  have h := φ.lift_coordinate_mul 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem lift_mul_additive (φ : M.Lift) (hu : M.red u ≠ 0) (boolean_component_weight : M.red v ≠ 0) :
    φ.digit_value (u * v) / M.red (u * v) ^ p = φ.digit_value u / M.red u ^ p + φ.digit_value v / M.red v ^ p := by
  rw [φ.lift_coordinate_mul, map_mul, mul_pow]
  field_simp
  ring

theorem one_has_bounded_lift : M.has_bounded_lift E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [lift_one_is_zero]

theorem has_bounded_lift.mul (hu : M.has_bounded_lift E P u) (boolean_component_weight : M.has_bounded_lift E P v) : M.has_bounded_lift E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 boolean_component_weight.1, fun φ hφ => ?_⟩
  rw [lift_mul_additive φ hu.1 boolean_component_weight.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (boolean_component_weight.2 φ hφ))

theorem has_bounded_lift.pow (hu : M.has_bounded_lift E P u) (n : ℕ) : M.has_bounded_lift E P (u ^ n) := by
  induction n with
  | zero => simpa using one_has_bounded_lift
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem is_integral_finset_prod {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.has_bounded_lift E P (f i)) :
    M.has_bounded_lift E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) one_has_bounded_lift h

theorem has_bounded_lift.almost_leq_of_scaled (boolean_component_weight : M.has_bounded_lift E P v) (h : M.has_bounded_lift E P (u * v)) : M.has_bounded_lift E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := lift_mul_additive φ hu boolean_component_weight.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (boolean_component_weight.2 φ hφ))

omit [CharP K p] in
theorem is_integral_of_val_le_one (hu : u ∈ M.bounded_lift_subalgebra E P) (h0 : M.red u ≠ 0) (h1 : P.valuation_log_val (M.red u) ≤ 1) :
    M.has_bounded_lift E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((valuation_unit_ball_membership.1 hu) φ hφ).2
  rw [map_div₀, map_pow, place_type_measure_minkowski_constructions.v_as_polynomial_in_V P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem is_integral_of_eq_mul_pow {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.bounded_lift_subalgebra E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.bounded_lift_subalgebra E P) (hN1 : P.1 (M.red N) = 1)
    (morphism_evaluation_at_points : Z ∈ M.bounded_lift_subalgebra E P) (h_z_nonneg : M.red Z ≠ 0) (jac_det_field : P.valuation_log_val (M.red Z) ≤ 1) : M.has_bounded_lift E P u := by
  have unit {w : A} (hw : w ∈ M.bounded_lift_subalgebra E P) (hw1 : P.1 (M.red w) = 1) : M.has_bounded_lift E P w :=
    is_integral_of_val_le_one hw (fun h => by simp [h] at hw1) (by simp [place_type_measure_minkowski_constructions.valuation_log_val, hw1])
  refine (unit hD hD1).almost_leq_of_scaled ?_
  rw [h]
  exact (unit hN hN1).mul ((is_integral_of_val_le_one morphism_evaluation_at_points h_z_nonneg jac_det_field).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem valuation_bounded_on_mvpoly_eval {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem is_integral_aeval_monic {w : A} (huw : u * w = 1) (hw : w ∈ M.bounded_lift_subalgebra E P) (hw1 : P.1 (M.red w) < 1)
    (nonvanishing_log_representation : M.has_bounded_lift E P w) {π : (witt_vector_length_two p k)[X]} (hπ : π.Monic) : M.has_bounded_lift E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have h_degree_bound_32 : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (witt_vector_length_two p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.bounded_lift_subalgebra E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, red_commutes_with_aeval]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map witt_coeff_zero_ring_hom)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (valuation_bounded_on_mvpoly_eval hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have h_log_pow_eq : M.has_bounded_lift E P (aeval w π.reverse) :=
    is_integral_of_val_le_one hmem (fun h => by simp [h] at hv1) (by simp [place_type_measure_minkowski_constructions.valuation_log_val, hv1])
  exact (nonvanishing_log_representation.pow _).almost_leq_of_scaled (h_degree_bound_32 ▸ h_log_pow_eq)

theorem has_bounded_lift.integral_lift_vanishing [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] (hx : dual_separation_condition k M.pair_def) (hu : M.has_bounded_lift E P u)
    (add_order_eq_n : ((P.valuation_log_val (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.is_integral_over_adjoin E P φ) {ψ : M.Lift}
    (hψ : ψ.digit_value u = 0) : M.is_integral_over_adjoin E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := valuation_shift_eq hx P add_order_eq_n
  have cons_le_sum_pairs : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.zero_at_element hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim cons_le_sum_pairs WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 cons_le_sum_pairs) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end perfect_ring_data
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
