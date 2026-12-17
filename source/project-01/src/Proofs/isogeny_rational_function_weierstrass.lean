import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section section_name_37

variable {product_finite_type : Type*} [Field product_finite_type] [DecidableEq product_finite_type]

def point_y_coordinate {W : WeierstrassCurve.Affine product_finite_type} : W.Point → product_finite_type
  | .zero => 0
  | .some _ y _ => y

variable (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point)

def division_polynomial_partial_fractions : RatFunc product_finite_type :=
  RatFunc.X + ∑ᶠ T ∈ nonzero_points_set l C,
    (algebraMap product_finite_type (RatFunc product_finite_type) ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) /
        (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) +
      2 * algebraMap product_finite_type (RatFunc product_finite_type) ((f l).eval (witt_index_inr_inr_inr_inl T)) /
        (RatFunc.X - algebraMap product_finite_type (RatFunc product_finite_type) (witt_index_inr_inr_inr_inl T)) ^ 2)

def normalized_rational_function : RatFunc product_finite_type :=
  (division_polynomial_partial_fractions l C + algebraMap product_finite_type (RatFunc product_finite_type) (a_le_t_minus_invR_times_J_t_eq_one l / 3)) / (to_fin_conversion l C : RatFunc product_finite_type)

def isogeny_rational_function (ξ : RatFunc product_finite_type) : RatFunc product_finite_type :=
  2 * algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) * rational_function_derivative_elliptic_torsion_conjecture ξ -
    algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (f l)) * ξ

def norm_tuple : product_finite_type := l * ∏ᶠ T ∈ nonzero_points_set l C, l / witt_index_inr_inr_inr_inl T ^ 2

def vector_of_six_elements : Fin 6 → product_finite_type := ![1, l, a l, P l C, Q l C, R l C]

abbrev span_2 (L : Type*) [Field L] [Algebra product_finite_type L] [DecidableEq L] :
    (augmented_label l).toAffine.Point →+ ((augmented_label l).toAffine⁄L).Point :=
  Point.baseChange (W' := (augmented_label l).toAffine) product_finite_type L

end section_name_37

def m_function_identity : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
    normalized_rational_function l C = RatFunc.X + algebraMap product_finite_type (RatFunc product_finite_type) (p l C) - M l (relation_module l C)

def rational_function_summation_identity : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra product_finite_type L] [DecidableEq L] (S : ((augmented_label l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ span_2 l L T) →
        RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl S) (division_polynomial_partial_fractions l C) =
          witt_index_inr_inr_inr_inl S + ∑ᶠ T ∈ nonzero_points_set l C, (witt_index_inr_inr_inr_inl (S + span_2 l L T) - algebraMap product_finite_type L (witt_index_inr_inr_inr_inl T))

def derivative_summation_identity : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra product_finite_type L] [DecidableEq L] (S : ((augmented_label l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ span_2 l L T) →
        point_y_coordinate S * RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl S) (rational_function_derivative_elliptic_torsion_conjecture (division_polynomial_partial_fractions l C)) =
          ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), point_y_coordinate (S + span_2 l L T)

def translation_invariance_property : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra product_finite_type L] [DecidableEq L] (S : ((augmented_label l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ span_2 l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl (S + span_2 l L U)) (division_polynomial_partial_fractions l C) =
            RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl S) (division_polynomial_partial_fractions l C) ∧
          point_y_coordinate (S + span_2 l L U) *
                              RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl (S + span_2 l L U)) (rational_function_derivative_elliptic_torsion_conjecture (division_polynomial_partial_fractions l C)) =
            point_y_coordinate S * RatFunc.eval (algebraMap product_finite_type L) (witt_index_inr_inr_inr_inl S) (rational_function_derivative_elliptic_torsion_conjecture (division_polynomial_partial_fractions l C))

def polynomial_aeval_identity : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) * rational_function_derivative_elliptic_torsion_conjecture (division_polynomial_partial_fractions l C) ^ 2 = aeval (division_polynomial_partial_fractions l C) (g l C)

def transformed_polynomial_aeval_identity : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) * rational_function_derivative_elliptic_torsion_conjecture (normalized_rational_function l C) ^ 2 =
        (to_fin_conversion l C : RatFunc product_finite_type) * aeval (normalized_rational_function l C) (transformed_cubic l C)

def m_function_decomposition : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] (l : product_finite_type) (ξ : RatFunc product_finite_type),
    isogeny_rational_function l ξ = algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) * M l (ξ / algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l))

def m_function_triviality : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc product_finite_type) (α β : product_finite_type),
      M l z = algebraMap product_finite_type (RatFunc product_finite_type) α + algebraMap product_finite_type (RatFunc product_finite_type) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def derivation_compatibility_elliptic_main_results : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (δ : Derivation ℤ product_finite_type product_finite_type), δ l = 1 →
      ∀ i : Fin 5, δ (tuple_l_a_P_Q_R l C i) = MvPolynomial.aeval (tuple_l_a_P_Q_R l C) (D ℤ (MvPolynomial.X i))

def zero_counting_strip : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] [Finite C'],
      to_fin_conversion l C = to_fin_conversion l C' → tuple_l_a_P_Q_R l C = tuple_l_a_P_Q_R l C' → C = C'

def zero_counting_open_domain : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (tuple_l_a_P_Q_R l C) (second_deriv_exists_at ℤ) ≠ 0

def predicate_holds_elliptic_main_results : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], good_basis_data (tuple_l_a_P_Q_R l C)

def height_bound_inequality_elliptic_main_results : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      Height.logHeight (vector_of_six_elements l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * weighted_sum_sieve_parameters_and_approximation l + 25 * Real.log (6 * (to_fin_conversion l C : ℝ))

def height_bound_for_nonmember_subgroup : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], origin_point l hl ∉ C →
      weighted_sum_sieve_parameters_and_approximation (norm_tuple l C) ≤ 2 * weighted_sum_sieve_parameters_and_approximation l + 20 * Real.log (2 * (to_fin_conversion l C : ℝ))

end

end elliptic_torsion_conjecture.V
