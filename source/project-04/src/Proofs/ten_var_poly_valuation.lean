import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.derivation_extension_norms
import Proofs.sl3_derivation_taylor_series
import Proofs.fin_prefix_degree_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

abbrev ten_var_poly : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : ten_var_poly →+* F := (aeval x).toRingHom

def discriminant_poly_second_half_variable : ten_var_poly := second_half_variable 0 - first_half_variable 0

def bind_substitution (b : Y) : ten_var_poly := bind₁ first_half_variable b

def auxiliary_poly_mu_c (μ c : ℕ) : ten_var_poly :=
  C (μ.factorial : ℤ) * discriminant_poly_second_half_variable ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * auxiliary_polynomial_mu μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)

def interpolation_polynomial_valuation_height_main (μ T c : ℕ) : Polynomial ten_var_poly :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        bind_substitution ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)))) * Polynomial.X ^ (j - μ - 1)

def homogeneous_eval_valuation_height_main {F : Type*} [CommRing F] (partial_derivative_product : Polynomial ten_var_poly) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (partial_derivative_product.natDegree + 1), ev x (partial_derivative_product.coeff n) * u ^ n * v ^ (partial_derivative_product.natDegree - n)

def variable_reduction_property (z : ℕ) (f g : ten_var_poly) : Prop :=
  ∃ A B : ten_var_poly, A.vars ⊆ fin_lt_prefix_10 z ∧ B.vars ⊆ fin_lt_prefix_10 z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ fin_lt_prefix_10 (z - 1)

def auxiliary_polynomial_construction_valuation_height_main (lam : Fin 10 → ten_var_poly) (μ T' c : ℕ) (N partial_derivative_product : Polynomial ten_var_poly) (α β' : ten_var_poly) :
    Polynomial ten_var_poly :=
  Polynomial.C (C (((T' + μ).factorial ^ partial_derivative_product.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (partial_derivative_product.natDegree + 1),
      Polynomial.C (partial_derivative_product.coeff (partial_derivative_product.natDegree - i) *
          C (((T' + μ).factorial ^ (partial_derivative_product.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) ^ i

def evaluate_substitution_poly {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (minus_endomorphism j c i)

def bind_family_polynomials (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → ten_var_poly) : Fin 10 → ten_var_poly :=
  fun i => bind₁ (upper_unipotent_3x3 j c) (P i)

def bind_moment_polynomials (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → ten_var_poly) : Fin 10 → ten_var_poly :=
  fun i => bind₁ mu (minus_endomorphism j c i)

def almost_complex_lattice_automorphic : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → ten_var_poly), 1024 ≤ δ → full_solution_conditions x z δ ξ lam mu m →
    (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) →
    ∀ (aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay : Fin 10) (c1 c2 : Fin 10 → ℕ), aeval_ring_hom_transcendence_composite_result.val < z → j_cusp_form_discriminant_decay.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      full_solution_conditions x z δ (evaluate_substitution_poly aeval_ring_hom_transcendence_composite_result c1 ξ) (bind_family_polynomials aeval_ring_hom_transcendence_composite_result c1 lam) (bind_moment_polynomials aeval_ring_hom_transcendence_composite_result c1 mu) (bind_family_polynomials aeval_ring_hom_transcendence_composite_result c1 m) ∧
      full_solution_conditions x z δ (evaluate_substitution_poly j_cusp_form_discriminant_decay c2 (evaluate_substitution_poly aeval_ring_hom_transcendence_composite_result c1 ξ)) (bind_family_polynomials j_cusp_form_discriminant_decay c2 (bind_family_polynomials aeval_ring_hom_transcendence_composite_result c1 lam))
        (bind_moment_polynomials j_cusp_form_discriminant_decay c2 (bind_moment_polynomials aeval_ring_hom_transcendence_composite_result c1 mu)) (bind_family_polynomials j_cusp_form_discriminant_decay c2 (bind_family_polynomials aeval_ring_hom_transcendence_composite_result c1 m))

def main_existence_statement_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → ten_var_poly),
    1024 ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), intermediate_field_adjoin_condition z δ ξ m η →
      ∃ N : Polynomial ten_var_poly, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ height_bound_definition δ ∧
        (∀ i, (N.coeff i).vars ⊆ fin_lt_prefix_10 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          mv_polynomial_l1_norm_height_bounds_and_derivations (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (difference_of_lam_evaluations lam η) = 0

def valuation_sum_bound_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial ten_var_poly) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.adic_abv_on_spectrum w t < 1 ∧
      Core.adic_abv_on_spectrum w ((N.map (ev ξ)).eval t) ≤ Core.adic_abv_on_spectrum w t) →
    ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def derivation_nonvanishing_valuation_height_main_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → ten_var_poly)
    (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), intermediate_field_adjoin_condition z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : cyclotomic_field_class) (d : Fin 10 → Derivation ℚ cyclotomic_field_class cyclotomic_field_class),
    (∀ i : Fin 10, i.val < z → dual_basis_derivation z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ valuation_bound_submodule : ten_var_poly, valuation_bound_submodule.vars ⊆ fin_lt_prefix_10 z → 0 < valuation_bound_submodule.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ valuation_bound_submodule.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        is_leading_term_filtered_submodule_leading_term_transcendence w (bind₁ (upper_unipotent_3x3 w c) valuation_bound_submodule) ∧
        ∀ d' : Derivation ℚ cyclotomic_field_class cyclotomic_field_class, dual_basis_derivation z (fun i => aeval η (minus_endomorphism w c i)) d' w → d' l ≠ 0

def transcendental_valuation_cardinality : Prop :=
  ∀ (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K] (σ : K),
    Transcendental sum_lo_sq_times σ → FiniteDimensional (IntermediateField.adjoin sum_lo_sq_times {σ}) K →
    ∀ (N : Polynomial sum_lo_sq_times) (ρ diagonal_twist : ℕ), N ≠ 0 → N.natDegree ≤ diagonal_twist →
      Module.finrank (IntermediateField.adjoin sum_lo_sq_times {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, valuation_admissibility_height_bounds_and_derivations (κ := sum_lo_sq_times) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ diagonal_twist * ρ

def valuation_min_selection : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x discriminant_poly_second_half_variable ≠ 0 →
      (∀ j, 0 < nu j (aeval x discriminant_poly_second_half_variable) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (auxiliary_polynomial_mu μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (auxiliary_poly_mu_c μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (auxiliary_poly_mu_c μ c)) = min (nu j (aeval x discriminant_poly_second_half_variable ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (auxiliary_polynomial_mu μ i))) ∧
          nu j (aeval x (auxiliary_poly_mu_c μ c)) ≤ nu j (aeval x discriminant_poly_second_half_variable ^ μ)

def matrix_modular_reduction_p_adic : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → ten_var_poly),
    1024 ≤ δ → ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), intermediate_field_adjoin_condition z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ valuation_bound_submodule : ten_var_poly, is_leading_term_filtered_submodule_leading_term_transcendence w valuation_bound_submodule → valuation_bound_submodule.totalDegree ≤ δ ^ 14 →
    difference_of_lam_evaluations lam η ≠ 0 →
    (∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
      0 < nu (difference_of_lam_evaluations lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (auxiliary_polynomial_mu (delta_pow_28 δ) i)) / ((delta_pow_28 δ).factorial : cyclotomic_field_class)) ≤
          (((delta_pow_28 δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
        0 < nu (aeval η valuation_bound_submodule) →
          nu (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) = min (nu (difference_of_lam_evaluations lam η ^ (delta_pow_28 δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (auxiliary_polynomial_mu (delta_pow_28 δ) i)))) ∧
            nu (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) ≤ nu (difference_of_lam_evaluations lam η ^ delta_pow_28 δ)

def valuation_dependent_determinant : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → ten_var_poly), 1024 ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), intermediate_field_adjoin_condition z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ valuation_bound_submodule : ten_var_poly, is_leading_term_filtered_submodule_leading_term_transcendence w valuation_bound_submodule → valuation_bound_submodule.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → difference_of_lam_evaluations lam η ≠ 0 → aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) ≠ 0 →
    (∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
      0 < nu (aeval η valuation_bound_submodule) →
        nu (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) ≤ nu (difference_of_lam_evaluations lam η ^ delta_pow_28 δ)) →
    ∃ partial_derivative_product : Polynomial ten_var_poly,
      (∀ n, (partial_derivative_product.coeff n).vars ⊆ fin_lt_prefix_10 z) ∧ (∀ n ≤ partial_derivative_product.natDegree, (partial_derivative_product.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (partial_derivative_product.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (partial_derivative_product.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      homogeneous_eval_valuation_height_main partial_derivative_product η (difference_of_lam_evaluations lam η ^ delta_pow_28 δ) (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) = 0 ∧
      variable_reduction_property z valuation_bound_submodule partial_derivative_product.leadingCoeff

def place_wise_height_bound : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ valuation_bound_submodule index_three : ten_var_poly, is_leading_term_filtered_submodule_leading_term_transcendence w valuation_bound_submodule → valuation_bound_submodule.totalDegree ≤ δ ^ 14 →
    mv_polynomial_l1_norm_height_bounds_and_derivations valuation_bound_submodule ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    index_three.vars ⊆ fin_lt_prefix_10 z → index_three.totalDegree ≤ δ ^ 43 → mv_polynomial_l1_norm_height_bounds_and_derivations index_three ≤ 2 ^ (δ ^ 892) → variable_reduction_property z valuation_bound_submodule index_three →
      ∃ α β' : ten_var_poly, α.vars ⊆ fin_lt_prefix_10 z ∧ β'.vars ⊆ fin_lt_prefix_10 z ∧ α * valuation_bound_submodule + β' * index_three ≠ 0 ∧
        (α * valuation_bound_submodule + β' * index_three).vars ⊆ fin_lt_prefix_10 (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * valuation_bound_submodule + β' * index_three).totalDegree ≤ δ ^ 62 ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations α ≤ 2 ^ (δ ^ 1530) ∧ mv_polynomial_l1_norm_height_bounds_and_derivations β' ≤ 2 ^ (δ ^ 1530) ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations (α * valuation_bound_submodule + β' * index_three) ≤ 2 ^ (δ ^ 1530)

def valuation_approximation_inequality_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.graded_valuation_witt_vectors w y q (T' + μ) →
      Core.adic_abv_on_spectrum w (((T' + μ).factorial : F) * aeval (append_five y q) (auxiliary_poly_mu_c μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).eval₂ (ev (append_five y q)) (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T'

def valuation_transfer_via_polynomial : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → ten_var_poly), (∀ i, aeval ξ (lam i) = append_five y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N partial_derivative_product : Polynomial ten_var_poly) (α β' : ten_var_poly), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      homogeneous_eval_valuation_height_main partial_derivative_product ξ ((q 0 - y 0) ^ μ) (aeval (append_five y q) (auxiliary_poly_mu_c μ c)) = 0 →
      Core.adic_abv_on_spectrum w (((T' + μ).factorial : F) * aeval (append_five y q) (auxiliary_poly_mu_c μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).eval₂ (ev (append_five y q)) (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T' →
      Core.adic_abv_on_spectrum w (((auxiliary_polynomial_construction_valuation_height_main lam μ T' c N partial_derivative_product α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T'

def main_valuation_bound_conclusion_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → ten_var_poly), 1024 ≤ K → K ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N partial_derivative_product : Polynomial ten_var_poly) (α β' : ten_var_poly), c ≤ 3 * δ ^ 24 →
      is_leading_term_filtered_submodule_leading_term_transcendence w (N.coeff 0) → N.natDegree ≤ height_bound_definition δ →
      (∀ i, (N.coeff i).vars ⊆ fin_lt_prefix_10 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (partial_derivative_product.coeff n).vars ⊆ fin_lt_prefix_10 z) → (∀ n ≤ partial_derivative_product.natDegree, (partial_derivative_product.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (partial_derivative_product.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (partial_derivative_product.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ fin_lt_prefix_10 z → β'.vars ⊆ fin_lt_prefix_10 z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      mv_polynomial_l1_norm_height_bounds_and_derivations α ≤ 2 ^ (δ ^ 1530) → mv_polynomial_l1_norm_height_bounds_and_derivations β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * partial_derivative_product.leadingCoeff).vars ⊆ fin_lt_prefix_10 (z - 1) →
      0 < (α * N.coeff 0 + β' * partial_derivative_product.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * partial_derivative_product.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' norm_quotient_bound : ℕ, 1 ≤ norm_quotient_bound ∧ T' = K * norm_quotient_bound ∧ T' ≤ δ ^ 673 ∧
        ∃ is_fourier_type : ten_var_poly, is_fourier_type ≠ 0 ∧ is_fourier_type.vars ⊆ fin_lt_prefix_10 z ∧ is_fourier_type.totalDegree ≤ norm_quotient_bound ∧
          low_rank_decomposition_circuit_complexity_encoding_3 (bind₁ (minus_endomorphism w c1) is_fourier_type) (V_sum δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.adic_abv_on_spectrum p (((auxiliary_polynomial_construction_valuation_height_main lam (delta_pow_28 δ) T' c N partial_derivative_product α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.adic_abv_on_spectrum p (q 0 - y 0) ^ T' →
            Core.adic_abv_on_spectrum p (aeval ξ is_fourier_type) ≤ Core.adic_abv_on_spectrum p (q 0 - y 0) ^ T'

def height_sum_bound_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → ten_var_poly), inverse_polynomial_pair δ lam mu → (∀ i, aeval ξ (lam i) = append_five y q i) →
    ∀ (K norm_quotient_bound T' : ℕ) (is_fourier_type : ten_var_poly) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ norm_quotient_bound → T' = K * norm_quotient_bound → is_fourier_type.totalDegree ≤ norm_quotient_bound → low_rank_decomposition_circuit_complexity_encoding_3 is_fourier_type (V_sum δ) →
      aeval ξ is_fourier_type ≠ 0 → (∀ w ∈ S, Core.adic_abv_on_spectrum w (aeval ξ is_fourier_type) ≤ Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.concat_five_vectors y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (V_sum δ : ℝ)

def final_height_dichotomy : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), good_function_structure_probabilistic_independence_bounds y → good_function_structure_probabilistic_independence_bounds q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → ten_var_poly),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → full_solution_conditions (append_five y q) z δ ξ lam mu m → good_hypothesis z δ ξ →
      (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) →
        abs_log_height (y 0) ≤ (Core.height_bound_exponent_core_height_inequality K : ℝ) ∨ Core.auxiliary_polynomial_vanishing_core_height_inequality y (Core.height_bound_exponent_core_height_inequality K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.height_bound_exponent_core_height_inequality K, Core.graded_valuation_witt_vectors w y q T) →
            ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.concat_five_vectors y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.height_bound_exponent_core_height_inequality K : ℝ)

theorem main_theorem_valuation_height_main_2 (h2 : euclidean_plane) (h5 : final_height_dichotomy) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, h_symplectic_hypothesis, h_delta_lower_bound, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (append_five y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m h_symplectic_hypothesis h_delta_lower_bound hS hG hlm hm

end

end elliptic_torsion_conjecture.X
