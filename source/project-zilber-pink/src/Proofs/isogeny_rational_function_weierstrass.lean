import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section section_name_68

variable {saturation_set : Type*} [Field saturation_set] [DecidableEq saturation_set]

def point_y_coordinate {W : WeierstrassCurve.Affine saturation_set} : W.Point → saturation_set
  | .zero => 0
  | .some _ y _ => y

variable (l : saturation_set) (C : AddSubgroup (augmented_label l).toAffine.Point)

def def_height_bounds_and_constructions_4 : RatFunc saturation_set :=
  RatFunc.X + ∑ᶠ T ∈ nonzero_points_set l C,
    (algebraMap saturation_set (RatFunc saturation_set) ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) /
        (RatFunc.X - algebraMap saturation_set (RatFunc saturation_set) (witt_index_inr_inr_inr_inl T)) +
      2 * algebraMap saturation_set (RatFunc saturation_set) ((f l).eval (witt_index_inr_inr_inr_inl T)) /
        (RatFunc.X - algebraMap saturation_set (RatFunc saturation_set) (witt_index_inr_inr_inr_inl T)) ^ 2)

def normalized_rational_function : RatFunc saturation_set :=
  (def_height_bounds_and_constructions_4 l C + algebraMap saturation_set (RatFunc saturation_set) (a_le_t_minus_invR_times_J_t_eq_one l / 3)) / (prime_exponent_existence l C : RatFunc saturation_set)

def isogeny_rational_function (ξ : RatFunc saturation_set) : RatFunc saturation_set :=
  2 * algebraMap saturation_set[X] (RatFunc saturation_set) (f l) * rational_function_derivative_elliptic_torsion_conjecture ξ -
    algebraMap saturation_set[X] (RatFunc saturation_set) (derivative (f l)) * ξ

def indicator_nnreal_module_map_teichmuller : saturation_set := l * ∏ᶠ T ∈ nonzero_points_set l C, l / witt_index_inr_inr_inr_inl T ^ 2

def vector_of_six_elements : Fin 6 → saturation_set := ![1, l, a l, P l C, Q l C, R l C]

abbrev quarter_min (L : Type*) [Field L] [Algebra saturation_set L] [DecidableEq L] :
    (augmented_label l).toAffine.Point →+ ((augmented_label l).toAffine⁄L).Point :=
  Point.baseChange (W' := (augmented_label l).toAffine) saturation_set L

end section_name_68

def m_function_identity : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
    normalized_rational_function l C = RatFunc.X + algebraMap saturation_set (RatFunc saturation_set) (p l C) - M l (transfer_structure_linear_algebra_transfer l C)

def rational_function_summation_identity : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra saturation_set L] [DecidableEq L] (S : ((augmented_label l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ quarter_min l L T) →
        RatFunc.eval (algebraMap saturation_set L) (witt_index_inr_inr_inr_inl S) (def_height_bounds_and_constructions_4 l C) =
          witt_index_inr_inr_inr_inl S + ∑ᶠ T ∈ nonzero_points_set l C, (witt_index_inr_inr_inr_inl (S + quarter_min l L T) - algebraMap saturation_set L (witt_index_inr_inr_inr_inl T))

def derivative_summation_identity : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra saturation_set L] [DecidableEq L] (S : ((augmented_label l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ quarter_min l L T) →
        point_y_coordinate S * RatFunc.eval (algebraMap saturation_set L) (witt_index_inr_inr_inr_inl S) (rational_function_derivative_elliptic_torsion_conjecture (def_height_bounds_and_constructions_4 l C)) =
          ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), point_y_coordinate (S + quarter_min l L T)

def translation_invariance_property : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra saturation_set L] [DecidableEq L] (S : ((augmented_label l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ quarter_min l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap saturation_set L) (witt_index_inr_inr_inr_inl (S + quarter_min l L U)) (def_height_bounds_and_constructions_4 l C) =
            RatFunc.eval (algebraMap saturation_set L) (witt_index_inr_inr_inr_inl S) (def_height_bounds_and_constructions_4 l C) ∧
          point_y_coordinate (S + quarter_min l L U) *
                              RatFunc.eval (algebraMap saturation_set L) (witt_index_inr_inr_inr_inl (S + quarter_min l L U)) (rational_function_derivative_elliptic_torsion_conjecture (def_height_bounds_and_constructions_4 l C)) =
            point_y_coordinate S * RatFunc.eval (algebraMap saturation_set L) (witt_index_inr_inr_inr_inl S) (rational_function_derivative_elliptic_torsion_conjecture (def_height_bounds_and_constructions_4 l C))

def polynomial_aeval_identity : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      algebraMap saturation_set[X] (RatFunc saturation_set) (f l) * rational_function_derivative_elliptic_torsion_conjecture (def_height_bounds_and_constructions_4 l C) ^ 2 = aeval (def_height_bounds_and_constructions_4 l C) (g l C)

def transformed_polynomial_aeval_identity : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      algebraMap saturation_set[X] (RatFunc saturation_set) (f l) * rational_function_derivative_elliptic_torsion_conjecture (normalized_rational_function l C) ^ 2 =
        (prime_exponent_existence l C : RatFunc saturation_set) * aeval (normalized_rational_function l C) (transformed_cubic l C)

def m_function_decomposition : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] (l : saturation_set) (ξ : RatFunc saturation_set),
    isogeny_rational_function l ξ = algebraMap saturation_set[X] (RatFunc saturation_set) (f l) * M l (ξ / algebraMap saturation_set[X] (RatFunc saturation_set) (f l))

def m_function_triviality : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc saturation_set) (α β : saturation_set),
      M l z = algebraMap saturation_set (RatFunc saturation_set) α + algebraMap saturation_set (RatFunc saturation_set) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def derivation_compatibility_elliptic_main_results : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (δ : Derivation ℤ saturation_set saturation_set), δ l = 1 →
      ∀ i : Fin 5, δ (tuple_l_a_P_Q_R l C i) = MvPolynomial.aeval (tuple_l_a_P_Q_R l C) (D ℤ (MvPolynomial.X i))

def zero_counting_strip : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] [Finite C'],
      prime_exponent_existence l C = prime_exponent_existence l C' → tuple_l_a_P_Q_R l C = tuple_l_a_P_Q_R l C' → C = C'

def zero_counting_open_domain : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (tuple_l_a_P_Q_R l C) (poly_g ℤ) ≠ 0

def predicate_holds_elliptic_main_results : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], good_function_structure_probabilistic_independence_bounds (tuple_l_a_P_Q_R l C)

def height_bound_inequality_elliptic_main_results : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      Height.logHeight (vector_of_six_elements l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * weighted_sum_sieve_parameters_and_approximation l + 25 * Real.log (6 * (prime_exponent_existence l C : ℝ))

def height_bound_for_nonmember_subgroup : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], origin_point l hl ∉ C →
      weighted_sum_sieve_parameters_and_approximation (indicator_nnreal_module_map_teichmuller l C) ≤ 2 * weighted_sum_sieve_parameters_and_approximation l + 20 * Real.log (2 * (prime_exponent_existence l C : ℝ))

end

end elliptic_torsion_conjecture.V
