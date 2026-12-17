import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass
import Proofs.elliptic_curve_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def field_ring_hom_injective_nonsingular_lift : Prop :=
  ∀ (saturation_set h_product_finite_3 : Type) [Field saturation_set] [Field h_product_finite_3] [CharZero saturation_set] [DecidableEq saturation_set] [DecidableEq h_product_finite_3]
    (φ : saturation_set →+* h_product_finite_3) (l : saturation_set),
    ∃ m : (augmented_label l).toAffine.Point →+ (augmented_label (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : saturation_set) (h : (augmented_label l).toAffine.Nonsingular x y),
        ∃ h' : (augmented_label (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def frame_lambda_not_zero_or_one_torsion_valuation_bounds_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def frame_nonsingular_additive_bijective_torsion_valuation_bounds_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : triplet_structure W, fr.scaled_y0 (P + Q) = fr.scaled_y0 P + fr.scaled_y0 Q) ∧ Function.Bijective fr.scaled_y0

def frame_galois_equivariance_torsion_valuation_bounds_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : triplet_structure W,
      witt_index_inr_inr_inr_inl (fr.scaled_y0 (p_adic_main_theorem W σ P)) = σ (witt_index_inr_inr_inr_inl (fr.scaled_y0 P)) ∧
        F.point_y_coordinate (fr.scaled_y0 (p_adic_main_theorem W σ P)) = σ fr.s / fr.s * σ (F.point_y_coordinate (fr.scaled_y0 P))

def frame_j_invariant_formula_torsion_valuation_bounds_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (augmented_label fr.lam).c₄ ^ 3 / (augmented_label fr.lam).Δ

def x_coord_addition_subtraction_identities : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ S T : (augmented_label l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      witt_index_inr_inr_inr_inl (S + T) * witt_index_inr_inr_inr_inl (S - T) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 = (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2 ∧
        (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 =
          2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T

def solutions_are_algebraic_abc_hecke_algebraicity_3 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] (l valid_pair_predicate real_part : saturation_set),
    2 * (valid_pair_predicate + real_part) * (valid_pair_predicate * real_part + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * valid_pair_predicate * real_part =
      2 * real_part * (valid_pair_predicate - real_part) ^ 2 + 2 * (derivative (f l)).eval real_part * (valid_pair_predicate - real_part) + 4 * (f l).eval real_part

def doubling_x_coordinate_formula_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ T : (augmented_label l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (witt_index_inr_inr_inr_inl T) ≠ 0 ∧ witt_index_inr_inr_inr_inl (2 • T) = (witt_index_inr_inr_inr_inl T ^ 2 - l) ^ 2 / (4 * (f l).eval (witt_index_inr_inr_inr_inl T))

def two_torsion_translation_formula_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (augmented_label l).toAffine.Point, T ≠ 0 → T ≠ origin_point l hl → witt_index_inr_inr_inr_inl (T + origin_point l hl) = l / witt_index_inr_inr_inr_inl T

def sum_difference_polynomial_factorization_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ S T : (augmented_label l).toAffine.Point, S ≠ 0 → T ≠ 0 → witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T ≠ l →
      (S + T ≠ 0 → witt_index_inr_inr_inr_inl (S + T) ≠ 0) ∧ (S - T ≠ 0 → witt_index_inr_inr_inr_inl (S - T) ≠ 0) ∧
        Polynomial.C ((witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2) * (X - Polynomial.C (witt_index_inr_inr_inr_inl (S + T))⁻¹) *
            (X - Polynomial.C (witt_index_inr_inr_inr_inl (S - T))⁻¹) =
          Polynomial.C ((witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T) * X +
            Polynomial.C ((witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2)

def valuation_bound_torsion_points : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation saturation_set Γ₀) (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (T : (augmented_label l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (witt_index_inr_inr_inr_inl T) * v (n : saturation_set) ^ 2 ≤ max 1 (v l)

def complex_norm_bound_torsion_points : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (augmented_label l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖witt_index_inr_inr_inr_inl T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def valuation_ring_torsion_bound_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (O : ValuationSubring saturation_set) (l : saturation_set)
    (n : ℕ), 0 < n → O.valuation (2 * (n : saturation_set)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (augmented_label l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (witt_index_inr_inr_inr_inl T) ≤ 1 ∧ O.valuation (V.point_y_coordinate T) ≤ 1

def valuation_of_j_function_at_torsion_point_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (O : ValuationSubring saturation_set) (l : saturation_set)
    (n : ℕ), 0 < n → O.valuation (2 * (n : saturation_set)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (augmented_label l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.point_y_coordinate T) = 1

def valuation_of_x_difference_at_distinct_torsion_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (O : ValuationSubring saturation_set) (l : saturation_set)
    (n : ℕ), 0 < n → O.valuation (2 * (n : saturation_set)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (augmented_label l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) = 1

def functor_preserves_fn : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (w : AddValuation saturation_set (WithTop ℤ))
    (l : saturation_set) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (K0 : Subfield saturation_set) (e wl : ℕ),
      w (2 * (prime_exponent_existence l C : saturation_set)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (is_clearable_by_scaling l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (augmented_label l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (witt_index_inr_inr_inr_inl T) = 0)) ∧ origin_point l hl ∉ C0 ∧
            prime_exponent_existence l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def explicit_formula_for_weierstrass_p_torsion_valuation_bounds_2 : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], origin_point l hl ∉ C →
      V.indicator_nnreal_module_map_teichmuller l C = (prime_exponent_existence l C : saturation_set) * l +
        ∑ᶠ T ∈ nonzero_points_set l C, (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl (T + origin_point l hl) + 3 * witt_index_inr_inr_inr_inl (T + origin_point l hl) ^ 2)

def weierstrass_p_rationality_over_subfield : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], origin_point l hl ∉ C →
      ∀ K0 : Subfield saturation_set, l ∈ K0 → (∀ i : ℕ, (is_clearable_by_scaling l C).coeff i ∈ K0) → V.indicator_nnreal_module_map_teichmuller l C ∈ K0

def valuation_of_weierstrass_p : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (w : AddValuation saturation_set (WithTop ℤ))
    (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      (∀ T ∈ nonzero_points_set l C, w (witt_index_inr_inr_inr_inl T) = 0) → w (V.indicator_nnreal_module_map_teichmuller l C) = prime_exponent_existence l C • w l

end

end elliptic_torsion_conjecture.C
