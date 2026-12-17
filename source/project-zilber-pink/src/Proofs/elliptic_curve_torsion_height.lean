import Mathlib
import Proofs.normalized_log_height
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

theorem group_rank_identity {saturation_set : Type} [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set)
    (C : AddSubgroup (augmented_label l).toAffine.Point) : G.prepend_one_vector (tuple_l_a_P_Q_R l C) = V.vector_of_six_elements l C := by
  funext i
  fin_cases i <;> rfl

def weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (peirce_condition W) ≤ 6 * Module.finrank ℚ K

def division_polynomial_sum_closed_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : triplet_structure W),
    torsion_valuation_setup W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ peirce_condition W) → (∑ᶠ S ∈ nonzero_points_set fr.lam (fr.differential_matrix_data N T n), g.eval (witt_index_inr_inr_inr_inl S)) ∈ peirce_condition W

def prime_discriminant_height_or_galois_condition : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (adjoin_singleton_over_rat lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.adic_abv_on_spectrum v (ι lam) ≠ 1 ∨ Core.adic_abv_on_spectrum v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          approx_mod_integer w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.adic_abv_on_spectrum w a ≤ 1 → Core.adic_abv_on_spectrum w (s a - a) < 1)

def ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (saturation_set h_product_finite_3 : Type) [Field saturation_set] [Field h_product_finite_3] [CharZero saturation_set] [CharZero h_product_finite_3] [DecidableEq saturation_set]
    [DecidableEq h_product_finite_3] (φ : saturation_set →+* h_product_finite_3) (l : saturation_set)
    (m : (augmented_label l).toAffine.Point →+ (augmented_label (φ l)).toAffine.Point),
    (∀ (x y : saturation_set) (h : (augmented_label l).toAffine.Nonsingular x y),
        ∃ h' : (augmented_label (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      prime_exponent_existence (φ l) (C.map m) = prime_exponent_existence l C ∧ (∀ i, tuple_l_a_P_Q_R (φ l) (C.map m) i = φ (tuple_l_a_P_Q_R l C i)) ∧
        is_clearable_by_scaling (φ l) (C.map m) = (is_clearable_by_scaling l C).map φ ∧ V.indicator_nnreal_module_map_teichmuller (φ l) (C.map m) = φ (V.indicator_nnreal_module_map_teichmuller l C)

def ring_hom_preserves_extended_point_invariants_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (saturation_set h_product_finite_3 : Type) [Field saturation_set] [Field h_product_finite_3] [CharZero saturation_set] [CharZero h_product_finite_3] [DecidableEq saturation_set]
    [DecidableEq h_product_finite_3] (φ : saturation_set →+* h_product_finite_3) (l : saturation_set)
    (m : (augmented_label l).toAffine.Point →+ (augmented_label (φ l)).toAffine.Point),
    (∀ (x y : saturation_set) (h : (augmented_label l).toAffine.Nonsingular x y),
        ∃ h' : (augmented_label (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C],
      (prime_exponent_existence (φ l) (C.map m) = prime_exponent_existence l C ∧ (∀ i, tuple_l_a_P_Q_R (φ l) (C.map m) i = φ (tuple_l_a_P_Q_R l C i)) ∧
        is_clearable_by_scaling (φ l) (C.map m) = (is_clearable_by_scaling l C).map φ ∧ V.indicator_nnreal_module_map_teichmuller (φ l) (C.map m) = φ (V.indicator_nnreal_module_map_teichmuller l C)) ∧
      sum_x_coords (φ l) (C.map m) = φ (sum_x_coords l C) ∧ sum_deriv_f_eval (φ l) (C.map m) = φ (sum_deriv_f_eval l C) ∧
        auxiliary_main (φ l) (C.map m) = φ (auxiliary_main l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : triplet_structure W),
    torsion_valuation_setup W N T → ∀ fr : Frame W,
      NumberField (morphism_data_spectral_diophantine_framework fr T) ∧ IsGalois ℚ (morphism_data_spectral_diophantine_framework fr T) ∧ (∀ x ∈ peirce_condition W, x ∈ morphism_data_spectral_diophantine_framework fr T) ∧
      ∀ fr' ∈ ({fr, fr.frame_swap_01, fr.frame_swap_12} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ morphism_data_spectral_diophantine_framework fr T) (main_structural_property : (augmented_label (⟨fr'.lam, hl⟩ : morphism_data_spectral_diophantine_framework fr T)).toAffine.Point),
          addOrderOf main_structural_property = N ∧ ((witt_index_inr_inr_inr_inl main_structural_property : morphism_data_spectral_diophantine_framework fr T) : AlgebraicClosure K) = witt_index_inr_inr_inr_inl (fr'.scaled_y0 T) ∧
            ((point_y_coordinate main_structural_property : morphism_data_spectral_diophantine_framework fr T) : AlgebraicClosure K) = point_y_coordinate (fr'.scaled_y0 T)

def sum_closure_property_analytic_properties_cover_refinement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : triplet_structure W),
    torsion_valuation_setup W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.frame_swap_01, fr.frame_swap_12} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (peirce_condition W)), Core.adic_abv_on_spectrum v (2 * (N : peirce_condition W)) = 1 →
        Core.adic_abv_on_spectrum v fr'.frame_lambda_in_torsion_field < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α) ≠ 0 ∧ ∃ hγ : V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α) ∈ peirce_condition W,
          Core.adic_abv_on_spectrum v (⟨V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α), hγ⟩ : peirce_condition W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            weighted_sum_sieve_parameters_and_approximation (V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α)) ≤ 2 * weighted_sum_sieve_parameters_and_approximation fr'.lam + 20 * Real.log (2 * N)

def main_theorem_chain_1_elliptic_curve_torsion_height_bounds : Prop :=
  sum_closure_property_analytic_properties_cover_refinement → G.finite_place_sum_le_log_height_height_bounds_and_derivations_3 → G.divisor_count_cubed_bound → G.mahler_measure_nonneg_formula → G.sum_log_norm_bound_height_bounds_and_derivations → G.height_one_spectrum_finite_place_bijection → G.height_one_spectrum_valuation_properties → G.absolute_value_one_minus_x_bound → height_bound_for_frame_elliptic_curve_torsion_height_bounds_2

def prime_sum_log_bound_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : triplet_structure W),
    torsion_valuation_setup W N T → 5 ≤ N → ∀ (fr : Frame W) (kappa_abs_sum : ℕ), 1024 ≤ kappa_abs_sum →
      weighted_sum_sieve_parameters_and_approximation fr.lam ≤ (Core.bounded_by_rho kappa_abs_sum : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.bounded_by_rho kappa_abs_sum : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.bounded_by_rho kappa_abs_sum < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ∧
            ∀ v : HeightOneSpectrum (𝓞 (peirce_condition W)), (p : 𝓞 (peirce_condition W)) ∈ v.asIdeal →
              v.valuation (peirce_condition W) fr.frame_lambda_in_torsion_field = 1 ∧ v.valuation (peirce_condition W) (1 - fr.frame_lambda_in_torsion_field) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (peirce_condition W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.bounded_by_rho kappa_abs_sum : ℝ))

def main_theorem_chain_2_elliptic_curve_torsion_height_bounds : Prop := prime_sum_log_bound_elliptic_curve_torsion_height_bounds → zmod_two → frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3 → G.mahler_measure_nonneg_formula → G.height_one_spectrum_valuation_properties → main_trichotomy_bound

def frame_height_log_bound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : triplet_structure W),
      torsion_valuation_setup W N T → power_bound_property A B (Module.finrank ℚ K) ^ matrix_right_inverse < N → ∀ fr : Frame W,
        fr.H ≤ (power_bound_property A B (Module.finrank ℚ K) : ℝ) * (Core.bounded_by_rho (power_bound_property A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def main_theorem_chain_3_elliptic_curve_torsion_height_bounds : Prop := weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds → G.height_ratio_bound_under_ring_hom_height_bounds_and_derivations_3 → G.mahler_measure_nonneg_formula → height_bound_for_frame_elliptic_curve_torsion_height_bounds_2 → main_trichotomy_bound → frame_height_log_bound

def main_theorem_chain_4_elliptic_curve_torsion_height_bounds : Prop := G.equivariant_function_space → frame_height_log_bound → torsion_bound_dichotomy_elliptic_torsion_conjecture

end

end elliptic_torsion_conjecture.F
