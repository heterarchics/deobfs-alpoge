import Mathlib
import Proofs.weierstrass_localization
import Proofs.formally_etale_derivations
import Proofs.iterated_derivation_exponential
import Proofs.isogeny_rational_function_weierstrass
import Proofs.derivation_compat
import Proofs.valuation_derivation_existence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.localization_derivation_construction

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 parameter_y_at_least_one : L) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O)

theorem localization_at_prime_is_local_ring_localization_derivation_construction : IsLocalRing (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))

theorem localization_is_scalar_tower : IsScalarTower O (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))

theorem reduction_commutes_with_algebra_map_on_polynomials (q : MvPolynomial (Fin 2) O) :
    lift_to_O O x1 parameter_y_at_least_one hx hy (algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) q) = eval_ring_hom_derivation_existence_localization O x1 parameter_y_at_least_one hx hy q :=
  IsLocalization.lift_eq _ _

theorem lift_to_O_sends_x_coord_to_x1 : ((lift_to_O O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) : O) : L) = x1 := by
  rw [x_coord, reduction_commutes_with_algebra_map_on_polynomials, eval_ring_hom_derivation_existence_localization, MvPolynomial.eval_X]; rfl

theorem lift_to_O_sends_y_coord_to : ((lift_to_O O x1 parameter_y_at_least_one hx hy (y_coord O x1 parameter_y_at_least_one hx hy) : O) : L) = parameter_y_at_least_one := by
  rw [y_coord, reduction_commutes_with_algebra_map_on_polynomials, eval_ring_hom_derivation_existence_localization, MvPolynomial.eval_X]; rfl

theorem unit_of_reduction_is_unit (u : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (hu : IsUnit (lift_to_O O x1 parameter_y_at_least_one hx hy u)) : IsUnit u := by
  have := localization_at_prime_is_local_ring_localization_derivation_construction O x1 parameter_y_at_least_one hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (prime_ideal O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (prime_ideal O x1 parameter_y_at_least_one hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (lift_to_O O x1 parameter_y_at_least_one hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, reduction_commutes_with_algebra_map_on_polynomials]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem ring_hom_commutes_with_inverse {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem inverse_of_unit_is_unit_localization_derivation_construction {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem derivation_of_inverse {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def derivation_to_power_series_ring_hom_iterated_derivation_exponential {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism A L D α).1
    simp only [← hΦ, map_add]

theorem derivation_to_power_series_ring_hom_apply {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : derivation_to_power_series_ring_hom_iterated_derivation_exponential D α b = elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations D α b := rfl

theorem cubic_polynomial_eval_localization_derivation_construction {R : Type*} [CommRing R] (l u : R) : (cubic_polynomial_derivation_existence_localization l).eval u = u * (u - 1) * (u - l) := by
  simp [cubic_polynomial_derivation_existence_localization]

theorem derivative_of_cubic_polynomial {R : Type*} [CommRing R] (l u : R) :
    (derivative (cubic_polynomial_derivation_existence_localization l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [cubic_polynomial_derivation_existence_localization, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem field_cubic_polynomial_eval {E : Type} [Field E] (l u : E) : (elliptic_torsion_conjecture.f l).eval u = u * (u - 1) * (u - l) := by
  simp [elliptic_torsion_conjecture.f]

theorem field_cubic_polynomial_derivative_eval {E : Type} [Field E] (l u : E) :
    (derivative (elliptic_torsion_conjecture.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [elliptic_torsion_conjecture.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end elliptic_torsion_conjecture.L.localization_derivation_construction

namespace elliptic_torsion_conjecture.L.localization_derivation_construction

open Polynomial WeierstrassCurve.Affine

noncomputable section

section section_ctx

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 parameter_y_at_least_one : L) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O)

theorem torsion_point_evaluation_via_cyclic_group {E : Type} [Field E] [DecidableEq E] (α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_cone_admissibility : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (x_coord O x1 parameter_y_at_least_one hx hy))
          (α (y_coord O x1 parameter_y_at_least_one hx hy)))
        (hi : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (point_recursion O x1 parameter_y_at_least_one hx hy i).1)
          (α (point_recursion O x1 parameter_y_at_least_one hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (hu2 : IsUnit (2 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (h_is_unit_4 : IsUnit (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (hul : IsUnit (2 * lambda_slope O x1 parameter_y_at_least_one hx hy * (lambda_slope O x1 parameter_y_at_least_one hx hy - 1)))
    (h1 : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (x_coord O x1 parameter_y_at_least_one hx hy)) (α (y_coord O x1 parameter_y_at_least_one hx hy)))
    (add_order_eq_n : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) = tuple_l_a_P_Q_R (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      X_sub_C_ne_zero_2 (i • Point.some _ _ h1) = α (point_recursion O x1 parameter_y_at_least_one hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨h_coeff_eq_10, hi', he⟩ := h_cone_admissibility i hi.1 hi.2
    have coroot_commutes_with_other_e : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [coroot_commutes_with_other_e]
    rfl
  have hC : nonzero_points_set (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [nonzero_points_set, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, valuation_subring_integral_2⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, add_order_eq_n] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at valuation_subring_integral_2
      · exact h0
    · rintro ⟨k, ⟨transition_matrix_existence, transition_bound⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨h_coeff_eq_10, hi', he⟩ := h_cone_admissibility k transition_matrix_existence transition_bound
      have coroot_commutes_with_other_e : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [coroot_commutes_with_other_e]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ nonzero_points_set (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, add_order_eq_n]; exact hi.2)
      (by rw [Set.mem_Iio, add_order_eq_n]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (point_recursion O x1 parameter_y_at_least_one hx hy i).1) = sum_x_coords (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, sum_x_coords, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have height_eq_one_when_in_ring : α (∑ i ∈ Finset.Ioo 0 N, derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1) = sum_deriv_f_eval (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, sum_deriv_f_eval, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, derivative_eval_2, derivative_of_cubic_polynomial, field_cubic_polynomial_derivative_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have algebraic_integral_closure_valuation_characterization : α (∑ i ∈ Finset.Ioo 0 N, (2 * (cubic_polynomial_derivation_existence_localization (lambda_slope O x1 parameter_y_at_least_one hx hy)).eval (point_recursion O x1 parameter_y_at_least_one hx hy i).1 +
      (point_recursion O x1 parameter_y_at_least_one hx hy i).1 * derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1)) = sum_2f_plus_x_deriv (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, sum_2f_plus_x_deriv, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, derivative_eval_2, derivative_of_cubic_polynomial, field_cubic_polynomial_derivative_eval, cubic_polynomial_eval_localization_derivation_construction, field_cubic_polynomial_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((to_fin_conversion (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [to_fin_conversion, Nat.card_zmultiples, add_order_eq_n]
  have map_inv_three : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [ring_hom_commutes_with_inverse α _ hu3, map_ofNat]
  have inv_27_eq : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [ring_hom_commutes_with_inverse α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have opaque_X_property_from_group_data : α (Ring.inverse (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) = (N : E)⁻¹ := by
    rw [ring_hom_commutes_with_inverse α _ h_is_unit_4, map_natCast]
  have h_inverse_eq : α (Ring.inverse (9 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [ring_hom_commutes_with_inverse α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)).mul (h_is_unit_4.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have norm_inv_two_i_complex_le_one : α (Ring.inverse (2 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [ring_hom_commutes_with_inverse α _ (hu2.mul (h_is_unit_4.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : α (Ring.inverse (2 * lambda_slope O x1 parameter_y_at_least_one hx hy * (lambda_slope O x1 parameter_y_at_least_one hx hy - 1))) = (2 * α (lambda_slope O x1 parameter_y_at_least_one hx hy) * (α (lambda_slope O x1 parameter_y_at_least_one hx hy) - 1))⁻¹ := by
    rw [ring_hom_commutes_with_inverse α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * lambda_slope O x1 parameter_y_at_least_one hx hy * (lambda_slope O x1 parameter_y_at_least_one hx hy - 1))) = elliptic_torsion_conjecture.a (α (lambda_slope O x1 parameter_y_at_least_one hx hy))
    rw [zero_set_degree_bound_degree_bounds_and_linear_dependence, elliptic_torsion_conjecture.a, one_div]
  · show α (((-(1 + lambda_slope O x1 parameter_y_at_least_one hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (point_recursion O x1 parameter_y_at_least_one hx hy i).1) *
        Ring.inverse (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) + lambda_slope O x1 parameter_y_at_least_one hx hy) = elliptic_torsion_conjecture.P (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, map_inv_three, hsx, opaque_X_property_from_group_data, elliptic_torsion_conjecture.P, elliptic_torsion_conjecture.p, hn, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + lambda_slope O x1 parameter_y_at_least_one hx hy)) ^ 2 - 3 * (lambda_slope O x1 parameter_y_at_least_one hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1)) * Ring.inverse (9 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 2)) =
        elliptic_torsion_conjecture.Q (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, h_inverse_eq, map_sub, map_mul, map_sub, map_mul, height_eq_one_when_in_ring, elliptic_torsion_conjecture.Q, hn, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + lambda_slope O x1 parameter_y_at_least_one hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + lambda_slope O x1 parameter_y_at_least_one hx hy)) * (lambda_slope O x1 parameter_y_at_least_one hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + lambda_slope O x1 parameter_y_at_least_one hx hy)) * ∑ i ∈ Finset.Ioo 0 N, derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (cubic_polynomial_derivation_existence_localization (lambda_slope O x1 parameter_y_at_least_one hx hy)).eval (point_recursion O x1 parameter_y_at_least_one hx hy i).1 +
            (point_recursion O x1 parameter_y_at_least_one hx hy i).1 * derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1))) *
        Ring.inverse (2 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) ^ 3)) = elliptic_torsion_conjecture.R (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, inv_27_eq, map_inv_three, norm_inv_two_i_complex_le_one, height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization]
    rw [elliptic_torsion_conjecture.R, hn, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    ring

theorem torsion_point_evaluation_via_cyclic_group_field {E : Type} [Field E] [DecidableEq E] (α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_cone_admissibility : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (x_coord O x1 parameter_y_at_least_one hx hy))
          (α (y_coord O x1 parameter_y_at_least_one hx hy)))
        (hi : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (point_recursion O x1 parameter_y_at_least_one hx hy i).1)
          (α (point_recursion O x1 parameter_y_at_least_one hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (hu2 : IsUnit (2 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (h_is_unit_4 : IsUnit (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy))
    (hul : IsUnit (2 * lambda_slope O x1 parameter_y_at_least_one hx hy * (lambda_slope O x1 parameter_y_at_least_one hx hy - 1)))
    (l' x' y' : E) (hl : α (lambda_slope O x1 parameter_y_at_least_one hx hy) = l') (hxx : α (x_coord O x1 parameter_y_at_least_one hx hy) = x')
    (h_eval_pair : α (y_coord O x1 parameter_y_at_least_one hx hy) = y') (h' : (augmented_label l').toAffine.Nonsingular x' y')
    (add_order_eq_n : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) = tuple_l_a_P_Q_R l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx h_eval_pair
  exact torsion_point_evaluation_via_cyclic_group O x1 parameter_y_at_least_one hx hy α N hN h_cone_admissibility hu3 hu2 h_is_unit_4 hul h' add_order_eq_n i

end section_ctx

end

end elliptic_torsion_conjecture.L.localization_derivation_construction

namespace elliptic_torsion_conjecture.L.localization_derivation_construction

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem automorphism_commutes_aeval {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem variables_generate_full_subring : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have cubic_diophantine_bound_for_helper_fn : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => cubic_diophantine_bound_for_helper_fn g

theorem derivation_from_leibniz_map {E : Type} [CommRing E] (δ : E → E) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ bound_add_diophantine_approximation_bounds_7
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, bound_add_diophantine_approximation_bounds_7⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 parameter_y_at_least_one : L) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O)

theorem existence_of_derivation_vanishing_on_base_with_prescribed_values : ∃ d : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), derivation_vanishes_on_base_derivation_existence_localization (O := O) d ∧
    d (x_coord O x1 parameter_y_at_least_one hx hy) = 0 ∧ d (y_coord O x1 parameter_y_at_least_one hx hy) = 1 := by
  haveI := localization_is_scalar_tower O x1 parameter_y_at_least_one hx hy
  obtain ⟨D', hD', -⟩ := elliptic_torsion_conjecture.G.derivation_extension_localization_result O (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)
    (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, x_coord, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, y_coord, hD', MvPolynomial.pderiv_X]; simp

theorem existence_of_special_derivation_localization_derivation_construction (N : ℕ) (d : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (h_derivation_vanishes_2 : derivation_vanishes_on_base_derivation_existence_localization (O := O) d)
    (hdl : d (lambda_slope O x1 parameter_y_at_least_one hx hy) = 0) (h_is_unit_diff : IsUnit (d (x_minus_base O x1 parameter_y_at_least_one hx hy N)))
    (hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1))) (h_two_y_is_unit : IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy)) :
    ∃ derivative_extension_analytic : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), derivation_vanishes_on_base_derivation_existence_localization (O := O) derivative_extension_analytic ∧
      derivative_extension_analytic (lambda_slope O x1 parameter_y_at_least_one hx hy) = 1 ∧ derivative_extension_analytic (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0 := by
  obtain ⟨e, h_derivation_4, hex, h_vanishing_6⟩ := existence_of_derivation_vanishing_on_base_with_prescribed_values O x1 parameter_y_at_least_one hx hy
  have e_x_times_x_minus_one : e (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have slope_eq_lambda : e (lambda_slope O x1 parameter_y_at_least_one hx hy) =
      -(2 * y_coord O x1 parameter_y_at_least_one hx hy * Ring.inverse (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1))) := by
    rw [lambda_slope, map_sub, hex, Derivation.leibniz, derivation_of_inverse e _ hw, e_x_times_x_minus_one, Derivation.leibniz_pow, h_vanishing_6]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (lambda_slope O x1 parameter_y_at_least_one hx hy)) := by
    rw [slope_eq_lambda]; exact (h_two_y_is_unit.mul (inverse_of_unit_is_unit_localization_derivation_construction _ hw)).neg
  have inverse_smul_eq_one : (Ring.inverse (e (lambda_slope O x1 parameter_y_at_least_one hx hy)) • e) (lambda_slope O x1 parameter_y_at_least_one hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (lambda_slope O x1 parameter_y_at_least_one hx hy)) • e -
    ((Ring.inverse (e (lambda_slope O x1 parameter_y_at_least_one hx hy)) • e) (x_minus_base O x1 parameter_y_at_least_one hx hy N) * Ring.inverse (d (x_minus_base O x1 parameter_y_at_least_one hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, h_derivation_4 c, h_derivation_vanishes_2 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ h_is_unit_diff, mul_one, sub_self]

end Main

theorem main_result_from_hypotheses_localization_derivation_construction (h_main_7 : main_existence_statement_derivation_existence_localization) (deriv_existence : derivation_existence_statement) : derivation_uniqueness_and_power_series := by
  classical
  intro L _ _ _ le_E_j x1 parameter_y_at_least_one h N O h5 add_order_eq_n hU hx hy
  obtain ⟨hx', hy', -, -, h_two_y_is_unit, -, hw, h_last_bound_2, h_cone_admissibility⟩ := h_main_7 L le_E_j x1 parameter_y_at_least_one h N O h5 add_order_eq_n hU
  obtain ⟨d, h_derivation_vanishes_2, -, -, hdl, -, height_bound_with_discriminant_height_and_lattice_definitions, -, h_remainder_19⟩ := deriv_existence L le_E_j x1 parameter_y_at_least_one h N O h5 add_order_eq_n hU hx hy
  have hdu : IsUnit (d (x_minus_base O x1 parameter_y_at_least_one hx hy N)) := unit_of_reduction_is_unit O x1 parameter_y_at_least_one hx hy _ h_remainder_19
  refine ⟨existence_of_special_derivation_localization_derivation_construction O x1 parameter_y_at_least_one hx hy N d h_derivation_vanishes_2 hdl hdu hw h_two_y_is_unit, ?_⟩
  intro derivative_extension_analytic closed_under_d h_analytic_4 h_derivative_extension Φ
  have logHeight_nat_bound : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have unit_preserve : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) := fun k hk => by
    have := hk.map (algebraMap O (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)); rwa [map_natCast] at this
  have h_is_unit_9 : IsUnit ((2 * N : ℕ) : O) := logHeight_nat_bound _ (by push_cast; exact hU.1)
  have h_two_is_unit : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at h_is_unit_9; exact isUnit_of_mul_isUnit_left h_is_unit_9
  have is_unit_expr : IsUnit (2 * (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) := by
    have := unit_preserve _ h_is_unit_9; push_cast at this; exact this
  have hu2 : IsUnit (2 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) := isUnit_of_mul_isUnit_left is_unit_expr
  have h_is_unit_4 : IsUnit (N : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) := isUnit_of_mul_isUnit_right is_unit_expr
  have hu3 : IsUnit (3 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) := by
    have := unit_preserve 3 (logHeight_nat_bound 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * lambda_slope O x1 parameter_y_at_least_one hx hy * (lambda_slope O x1 parameter_y_at_least_one hx hy - 1)) := by
    apply unit_of_reduction_is_unit
    have ha : IsUnit (lift_to_O O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [h_last_bound_2]; exact hU.2.2.1)
    have imaginary_part_inequality : IsUnit (lift_to_O O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [h_last_bound_2, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) = ((2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (h_two_is_unit.mul ha).mul imaginary_part_inequality
  let α0 : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* L := (algebraMap O L).comp (lift_to_O O x1 parameter_y_at_least_one hx hy)
  let S : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* PowerSeries L := derivation_to_power_series_ring_hom_iterated_derivation_exponential derivative_extension_analytic α0
  let α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have h_phi_vanishes : Φ (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic α0 (x_minus_base O x1 parameter_y_at_least_one hx hy N)) = 0
    rw [elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (lift_to_O O x1 parameter_y_at_least_one hx hy (x_minus_base O x1 parameter_y_at_least_one hx hy N)) = 0
      rw [height_bound_with_discriminant_height_and_lattice_definitions, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, h_derivative_extension, Function.iterate_fixed (map_zero derivative_extension_analytic), map_zero, smul_zero]
  have phi_map_eq : Φ (lambda_slope O x1 parameter_y_at_least_one hx hy) = PowerSeries.C le_E_j + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic α0 (lambda_slope O x1 parameter_y_at_least_one hx hy)) = _
    rw [elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (lift_to_O O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (lift_to_O O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy)) = le_E_j from h_last_bound_2]
      simp
    · rw [Function.iterate_one, h_analytic_4, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h_analytic_4, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero derivative_extension_analytic), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have h_laurent_series := h_cone_admissibility (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := h_laurent_series 1 (by omega) (by omega)
  have h_alpha_eq_zero : α (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (x_minus_base O x1 parameter_y_at_least_one hx hy N)) = 0
    rw [hS, h_phi_vanishes, map_zero]
  have h_alpha_coord_eq : α (point_recursion O x1 parameter_y_at_least_one hx hy (N - 1)).1 = α (x_coord O x1 parameter_y_at_least_one hx hy) := by
    have := h_alpha_eq_zero; rw [x_minus_base, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨witness_exists_6, hia, h_remainder_6⟩ := h_laurent_series (N - 1) (by omega) (by omega)
  have h_point_eq_2 : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := h_remainder_6.symm
  obtain ⟨h1b, hib, h_remainder_21⟩ := h_laurent_series (N - 2) (by omega) (by omega)
  have point_smul_eq : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := h_remainder_21.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have scalar_point_eq_zero : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 h_alpha_coord_eq with second_component_5 | second_component_5
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [h_point_eq_2]; simp only [Point.some.injEq]; exact ⟨h_alpha_coord_eq, second_component_5⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, point_smul_eq] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [h_point_eq_2, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨h_alpha_coord_eq, second_component_5⟩
      rw [hsplit, e1, neg_add_cancel]
  have h_add_order_eq_2 : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨scalar_point_eq_zero, fun m hm hm0 => ?_⟩
    obtain ⟨h_witness_37, hi, he⟩ := h_laurent_series m hm0 hm
    have coroot_commutes_with_other_e : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [coroot_commutes_with_other_e]; exact Point.some_ne_zero _
  have alpha_construct_tuple : ∀ i, α (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) =
      tuple_l_a_P_Q_R (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    torsion_point_evaluation_via_cyclic_group O x1 parameter_y_at_least_one hx hy α N (by omega) h_laurent_series hu3 hu2 h_is_unit_4 hul hT h_add_order_eq_2
  have tuple_alpha_eq : ∀ i, α0 (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) = tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    torsion_point_evaluation_via_cyclic_group_field O x1 parameter_y_at_least_one hx hy α0 N (by omega) (h_cone_admissibility L α0) hu3 hu2 h_is_unit_4 hul le_E_j x1 parameter_y_at_least_one h_last_bound_2
      (lift_to_O_sends_x_coord_to_x1 O x1 parameter_y_at_least_one hx hy) (lift_to_O_sends_y_coord_to O x1 parameter_y_at_least_one hx hy) h add_order_eq_n
  obtain ⟨norm_quotient_bound, hD0⟩ := derivation_from_leibniz_map (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @elliptic_torsion_conjecture.G.derivation_extension_localization_result ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ norm_quotient_bound
  have h_delta_prime_bound : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have h_bound_67 := h_delta_prime_bound
  have h_derivative_alpha : ∀ b, α (derivative_extension_analytic b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic α0 (derivative_extension_analytic b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic α0 b))
    rw [h_bound_67, (elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism _ L derivative_extension_analytic α0).2 b]
  have h_alpha_eq : α (lambda_slope O x1 parameter_y_at_least_one hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C le_E_j + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (lambda_slope O x1 parameter_y_at_least_one hx hy)) = _
    rw [hS, phi_map_eq]
  have kernel_nonzero : ∀ c : L, α (lambda_slope O x1 parameter_y_at_least_one hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [h_alpha_eq] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have alpha_slope_nonzero : α (lambda_slope O x1 parameter_y_at_least_one hx hy) ≠ 0 := by simpa using kernel_nonzero 0
  have h_alpha_ne_one : α (lambda_slope O x1 parameter_y_at_least_one hx hy) ≠ 1 := by simpa using kernel_nonzero 1
  have delta_eq_one : δ (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) = 1 := by
    rw [h_alpha_eq, h_bound_67, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_add_order_eq_2]; omega)
  have hV3 := elliptic_torsion_conjecture.V.main_result_derivation_compatibility (LaurentSeries L) (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) alpha_slope_nonzero h_alpha_ne_one
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ delta_eq_one
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic α0 (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i)) = _
    rw [(elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism _ L derivative_extension_analytic α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (derivative_extension_analytic (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i)) = α (MvPolynomial.aeval (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N k)) =
        tuple_l_a_P_Q_R (α (lambda_slope O x1 parameter_y_at_least_one hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext alpha_construct_tuple
    rw [h_derivative_alpha, alpha_construct_tuple, hV3 i, automorphism_commutes_aeval, hf2]
  refine ⟨h_phi_vanishes, phi_map_eq, hT, h_add_order_eq_2, fun i => alpha_construct_tuple i, fun i => ?_⟩
  have key := elliptic_torsion_conjecture.G.power_series_compatibility_with_derivation_result (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ variables_generate_full_subring Ψ hgen (MvPolynomial.X i)
  have psi_x_eq_phi : Ψ (MvPolynomial.X i) = Φ (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← psi_x_eq_phi, key]
  unfold elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic α0 _) = _
  rw [elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, automorphism_commutes_aeval]
  have hf : (fun k => α0 (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N k)) = tuple_l_a_P_Q_R le_E_j (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext tuple_alpha_eq
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end elliptic_torsion_conjecture.L.localization_derivation_construction

namespace elliptic_torsion_conjecture.L

theorem main_result_unconditional_wrapper : derivation_uniqueness_and_power_series := localization_derivation_construction.main_result_from_hypotheses_localization_derivation_construction main_existence_statement_under_valuation_conditions derivation_existence_with_boundary_conditions

end elliptic_torsion_conjecture.L
