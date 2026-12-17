import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.isogeny_rational_function_weierstrass
import Proofs.derivation_extension_norms
import Proofs.elliptic_curve_frame
import Proofs.log_height_invariance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem group_rank_identity {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) : G.prepend_one_vector (tuple_l_a_P_Q_R l C) = V.vector_of_six_elements l C := by
  funext i
  fin_cases i <;> rfl

def weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (two_torsion_field W) ≤ 6 * Module.finrank ℚ K

def division_polynomial_sum_closed_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ two_torsion_field W) → (∑ᶠ S ∈ nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n), g.eval (X_sub_C_ne_zero_2 S)) ∈ two_torsion_field W

def prime_discriminant_height_or_galois_condition : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (adjoin_singleton_over_rat lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.adic_abv_on_spectrum v (ι lam) ≠ 1 ∨ Core.adic_abv_on_spectrum v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          approx_mod_integer w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.adic_abv_on_spectrum w a ≤ 1 → Core.adic_abv_on_spectrum w (s a - a) < 1)

def ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (product_finite_type h_product_finite : Type) [Field product_finite_type] [Field h_product_finite] [CharZero product_finite_type] [CharZero h_product_finite] [DecidableEq product_finite_type]
    [DecidableEq h_product_finite] (φ : product_finite_type →+* h_product_finite) (l : product_finite_type)
    (m : (augmented_label l).toAffine.Point →+ (augmented_label (φ l)).toAffine.Point),
    (∀ (x y : product_finite_type) (h : (augmented_label l).toAffine.Nonsingular x y),
        ∃ h' : (augmented_label (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      to_fin_conversion (φ l) (C.map m) = to_fin_conversion l C ∧ (∀ i, tuple_l_a_P_Q_R (φ l) (C.map m) i = φ (tuple_l_a_P_Q_R l C i)) ∧
        product_linear_factors_elliptic_torsion_conjecture (φ l) (C.map m) = (product_linear_factors_elliptic_torsion_conjecture l C).map φ ∧ V.norm_tuple (φ l) (C.map m) = φ (V.norm_tuple l C)

def ring_hom_preserves_extended_point_invariants_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (product_finite_type h_product_finite : Type) [Field product_finite_type] [Field h_product_finite] [CharZero product_finite_type] [CharZero h_product_finite] [DecidableEq product_finite_type]
    [DecidableEq h_product_finite] (φ : product_finite_type →+* h_product_finite) (l : product_finite_type)
    (m : (augmented_label l).toAffine.Point →+ (augmented_label (φ l)).toAffine.Point),
    (∀ (x y : product_finite_type) (h : (augmented_label l).toAffine.Nonsingular x y),
        ∃ h' : (augmented_label (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      (to_fin_conversion (φ l) (C.map m) = to_fin_conversion l C ∧ (∀ i, tuple_l_a_P_Q_R (φ l) (C.map m) i = φ (tuple_l_a_P_Q_R l C i)) ∧
        product_linear_factors_elliptic_torsion_conjecture (φ l) (C.map m) = (product_linear_factors_elliptic_torsion_conjecture l C).map φ ∧ V.norm_tuple (φ l) (C.map m) = φ (V.norm_tuple l C)) ∧
      sum_x_coords (φ l) (C.map m) = φ (sum_x_coords l C) ∧ sum_deriv_f_eval (φ l) (C.map m) = φ (sum_deriv_f_eval l C) ∧
        sum_2f_plus_x_deriv (φ l) (C.map m) = φ (sum_2f_plus_x_deriv l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → ∀ fr : Frame W,
      NumberField (frame_normal_closure_field fr T) ∧ IsGalois ℚ (frame_normal_closure_field fr T) ∧ (∀ x ∈ two_torsion_field W, x ∈ frame_normal_closure_field fr T) ∧
      ∀ fr' ∈ ({fr, fr.frame_swap_01, fr.frame_swap_12} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ frame_normal_closure_field fr T) (tower_monotone_upper : (augmented_label (⟨fr'.lam, hl⟩ : frame_normal_closure_field fr T)).toAffine.Point),
          addOrderOf tower_monotone_upper = N ∧ ((X_sub_C_ne_zero_2 tower_monotone_upper : frame_normal_closure_field fr T) : AlgebraicClosure K) = X_sub_C_ne_zero_2 (fr'.frame_point_map T) ∧
            ((point_y_coordinate tower_monotone_upper : frame_normal_closure_field fr T) : AlgebraicClosure K) = point_y_coordinate (fr'.frame_point_map T)

def division_point_height_bound_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.frame_swap_01, fr.frame_swap_12} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (two_torsion_field W)), Core.adic_abv_on_spectrum v (2 * (N : two_torsion_field W)) = 1 →
        Core.adic_abv_on_spectrum v fr'.frame_lambda_in_torsion_field < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.norm_tuple fr'.lam (fr'.homogeneous_dynamical_system N T α) ≠ 0 ∧ ∃ hγ : V.norm_tuple fr'.lam (fr'.homogeneous_dynamical_system N T α) ∈ two_torsion_field W,
          Core.adic_abv_on_spectrum v (⟨V.norm_tuple fr'.lam (fr'.homogeneous_dynamical_system N T α), hγ⟩ : two_torsion_field W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            abs_log_height (V.norm_tuple fr'.lam (fr'.homogeneous_dynamical_system N T α)) ≤ 2 * abs_log_height fr'.lam + 20 * Real.log (2 * N)

def main_theorem_chain_1_elliptic_curve_torsion_height_bounds : Prop :=
  division_point_height_bound_elliptic_curve_torsion_height_bounds_3 → G.finite_place_sum_le_log_height_height_bounds_and_derivations_3 → G.divisor_count_cubed_bound → G.mahler_measure_nonneg_formula → G.sum_log_norm_bound_height_bounds_and_derivations → G.height_one_spectrum_finite_place_bijection → G.height_one_spectrum_valuation_properties → G.absolute_value_one_minus_x_bound → height_bound_for_frame_elliptic_curve_torsion_height_bounds_2

def prime_sum_log_bound_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → 5 ≤ N → ∀ (fr : Frame W) (kappa_abs_sum : ℕ), 1024 ≤ kappa_abs_sum →
      abs_log_height fr.lam ≤ (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.height_bound_exponent_core_height_inequality kappa_abs_sum < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ∧
            ∀ v : HeightOneSpectrum (𝓞 (two_torsion_field W)), (p : 𝓞 (two_torsion_field W)) ∈ v.asIdeal →
              v.valuation (two_torsion_field W) fr.frame_lambda_in_torsion_field = 1 ∧ v.valuation (two_torsion_field W) (1 - fr.frame_lambda_in_torsion_field) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (two_torsion_field W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ))

def main_theorem_chain_2_elliptic_curve_torsion_height_bounds : Prop := prime_sum_log_bound_elliptic_curve_torsion_height_bounds → zmod_two → frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3 → G.mahler_measure_nonneg_formula → G.height_one_spectrum_valuation_properties → main_trichotomy_bound

def frame_height_log_bound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
      torsion_valuation_setup W N T → explicit_torsion_bound A B (Module.finrank ℚ K) ^ large_exponent_constant < N → ∀ fr : Frame W,
        fr.H ≤ (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) * (Core.height_bound_exponent_core_height_inequality (explicit_torsion_bound A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def main_theorem_chain_3_elliptic_curve_torsion_height_bounds : Prop := weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds → G.height_ratio_bound_under_ring_hom_height_bounds_and_derivations_3 → G.mahler_measure_nonneg_formula → height_bound_for_frame_elliptic_curve_torsion_height_bounds_2 → main_trichotomy_bound → frame_height_log_bound

def cardinality_bound_or_descent : Prop := G.computable_predicate_equivalences → frame_height_log_bound → torsion_bound_dichotomy_elliptic_torsion_conjecture

end

end elliptic_torsion_conjecture.F
