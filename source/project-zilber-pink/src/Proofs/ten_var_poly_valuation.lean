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

abbrev sc_extended_class : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : sc_extended_class →+* F := (aeval x).toRingHom

def discriminant_poly_second_half_variable : sc_extended_class := second_half_variable 0 - first_half_variable 0

def bind_substitution (b : Y) : sc_extended_class := bind₁ first_half_variable b

def auxiliary_poly_mu_c (μ c : ℕ) : sc_extended_class :=
  C (μ.factorial : ℤ) * discriminant_poly_second_half_variable ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * weighted_mv_polynomial μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)

def interpolation_polynomial_valuation_height_main (μ T c : ℕ) : Polynomial sc_extended_class :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        bind_substitution ((D ℤ)^[j] (X (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)))) * Polynomial.X ^ (j - μ - 1)

def homogeneous_eval_valuation_height_main {F : Type*} [CommRing F] (eigenvector_equation : Polynomial sc_extended_class) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (eigenvector_equation.natDegree + 1), ev x (eigenvector_equation.coeff n) * u ^ n * v ^ (eigenvector_equation.natDegree - n)

def variable_reduction_property (z : ℕ) (f g : sc_extended_class) : Prop :=
  ∃ A B : sc_extended_class, A.vars ⊆ fin_lt_prefix_10 z ∧ B.vars ⊆ fin_lt_prefix_10 z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ fin_lt_prefix_10 (z - 1)

def auxiliary_polynomial_construction_valuation_height_main (lam : Fin 10 → sc_extended_class) (μ T' c : ℕ) (N eigenvector_equation : Polynomial sc_extended_class) (α β' : sc_extended_class) :
    Polynomial sc_extended_class :=
  Polynomial.C (C (((T' + μ).factorial ^ eigenvector_equation.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (eigenvector_equation.natDegree + 1),
      Polynomial.C (eigenvector_equation.coeff (eigenvector_equation.natDegree - i) *
          C (((T' + μ).factorial ^ (eigenvector_equation.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) ^ i

def evaluate_substitution_poly {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (minus_endomorphism j c i)

def bind_family_polynomials (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → sc_extended_class) : Fin 10 → sc_extended_class :=
  fun i => bind₁ (apply_equiv_x j c) (P i)

def bind_moment_polynomials (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → sc_extended_class) : Fin 10 → sc_extended_class :=
  fun i => bind₁ mu (minus_endomorphism j c i)

def almost_complex_lattice_automorphic : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → sc_extended_class), 1024 ≤ δ → full_solution_conditions x z δ ξ lam mu m →
    (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) →
    ∀ (delta_x_expansion_sum delta_eq_difference : Fin 10) (c1 c2 : Fin 10 → ℕ), delta_x_expansion_sum.val < z → delta_eq_difference.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      full_solution_conditions x z δ (evaluate_substitution_poly delta_x_expansion_sum c1 ξ) (bind_family_polynomials delta_x_expansion_sum c1 lam) (bind_moment_polynomials delta_x_expansion_sum c1 mu) (bind_family_polynomials delta_x_expansion_sum c1 m) ∧
      full_solution_conditions x z δ (evaluate_substitution_poly delta_eq_difference c2 (evaluate_substitution_poly delta_x_expansion_sum c1 ξ)) (bind_family_polynomials delta_eq_difference c2 (bind_family_polynomials delta_x_expansion_sum c1 lam))
        (bind_moment_polynomials delta_eq_difference c2 (bind_moment_polynomials delta_x_expansion_sum c1 mu)) (bind_family_polynomials delta_eq_difference c2 (bind_family_polynomials delta_x_expansion_sum c1 m))

def main_existence_statement_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → sc_extended_class),
    1024 ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), global_witt_condition z δ ξ m η →
      ∃ N : Polynomial sc_extended_class, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ height_bound_definition δ ∧
        (∀ i, (N.coeff i).vars ⊆ fin_lt_prefix_10 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          mv_polynomial_l1_norm_height_bounds_and_derivations (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (difference_of_lam_evaluations lam η) = 0

def valuation_sum_bound_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial sc_extended_class) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.adic_abv_on_spectrum w t < 1 ∧
      Core.adic_abv_on_spectrum w ((N.map (ev ξ)).eval t) ≤ Core.adic_abv_on_spectrum w t) →
    ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def derivation_nonvanishing_valuation_height_main_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → sc_extended_class)
    (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), global_witt_condition z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : cyclotomic_field_class) (d : Fin 10 → Derivation ℚ cyclotomic_field_class cyclotomic_field_class),
    (∀ i : Fin 10, i.val < z → dual_basis_derivation z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ triangular_action_conditions : sc_extended_class, triangular_action_conditions.vars ⊆ fin_lt_prefix_10 z → 0 < triangular_action_conditions.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ triangular_action_conditions.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        lead_condition w (bind₁ (apply_equiv_x w c) triangular_action_conditions) ∧
        ∀ d' : Derivation ℚ cyclotomic_field_class cyclotomic_field_class, dual_basis_derivation z (fun i => aeval η (minus_endomorphism w c i)) d' w → d' l ≠ 0

def transcendental_valuation_cardinality : Prop :=
  ∀ (entropy_bound_function K : Type) [Field entropy_bound_function] [CharZero entropy_bound_function] [Field K] [Algebra entropy_bound_function K] (σ : K),
    Transcendental entropy_bound_function σ → FiniteDimensional (IntermediateField.adjoin entropy_bound_function {σ}) K →
    ∀ (N : Polynomial entropy_bound_function) (ρ diagonal_twist : ℕ), N ≠ 0 → N.natDegree ≤ diagonal_twist →
      Module.finrank (IntermediateField.adjoin entropy_bound_function {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ diagonal_twist * ρ

def valuation_min_selection : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x discriminant_poly_second_half_variable ≠ 0 →
      (∀ j, 0 < nu j (aeval x discriminant_poly_second_half_variable) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (weighted_mv_polynomial μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (auxiliary_poly_mu_c μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (auxiliary_poly_mu_c μ c)) = min (nu j (aeval x discriminant_poly_second_half_variable ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (weighted_mv_polynomial μ i))) ∧
          nu j (aeval x (auxiliary_poly_mu_c μ c)) ≤ nu j (aeval x discriminant_poly_second_half_variable ^ μ)

def span_of_bilinear_pair : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → sc_extended_class),
    1024 ≤ δ → ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), global_witt_condition z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ triangular_action_conditions : sc_extended_class, lead_condition w triangular_action_conditions → triangular_action_conditions.totalDegree ≤ δ ^ 14 →
    difference_of_lam_evaluations lam η ≠ 0 →
    (∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
      0 < nu (difference_of_lam_evaluations lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (weighted_mv_polynomial (delta_pow_28 δ) i)) / ((delta_pow_28 δ).factorial : cyclotomic_field_class)) ≤
          (((delta_pow_28 δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
        0 < nu (aeval η triangular_action_conditions) →
          nu (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) = min (nu (difference_of_lam_evaluations lam η ^ (delta_pow_28 δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (weighted_mv_polynomial (delta_pow_28 δ) i)))) ∧
            nu (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) ≤ nu (difference_of_lam_evaluations lam η ^ delta_pow_28 δ)

def span_of_pair : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → sc_extended_class), 1024 ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), global_witt_condition z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ triangular_action_conditions : sc_extended_class, lead_condition w triangular_action_conditions → triangular_action_conditions.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → difference_of_lam_evaluations lam η ≠ 0 → aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) ≠ 0 →
    (∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
      0 < nu (aeval η triangular_action_conditions) →
        nu (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) ≤ nu (difference_of_lam_evaluations lam η ^ delta_pow_28 δ)) →
    ∃ eigenvector_equation : Polynomial sc_extended_class,
      (∀ n, (eigenvector_equation.coeff n).vars ⊆ fin_lt_prefix_10 z) ∧ (∀ n ≤ eigenvector_equation.natDegree, (eigenvector_equation.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (eigenvector_equation.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (eigenvector_equation.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      homogeneous_eval_valuation_height_main eigenvector_equation η (difference_of_lam_evaluations lam η ^ delta_pow_28 δ) (aeval η (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c))) = 0 ∧
      variable_reduction_property z triangular_action_conditions eigenvector_equation.leadingCoeff

def normalized_projection_continuity : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ triangular_action_conditions index_three : sc_extended_class, lead_condition w triangular_action_conditions → triangular_action_conditions.totalDegree ≤ δ ^ 14 →
    mv_polynomial_l1_norm_height_bounds_and_derivations triangular_action_conditions ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    index_three.vars ⊆ fin_lt_prefix_10 z → index_three.totalDegree ≤ δ ^ 43 → mv_polynomial_l1_norm_height_bounds_and_derivations index_three ≤ 2 ^ (δ ^ 892) → variable_reduction_property z triangular_action_conditions index_three →
      ∃ α β' : sc_extended_class, α.vars ⊆ fin_lt_prefix_10 z ∧ β'.vars ⊆ fin_lt_prefix_10 z ∧ α * triangular_action_conditions + β' * index_three ≠ 0 ∧
        (α * triangular_action_conditions + β' * index_three).vars ⊆ fin_lt_prefix_10 (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * triangular_action_conditions + β' * index_three).totalDegree ≤ δ ^ 62 ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations α ≤ 2 ^ (δ ^ 1530) ∧ mv_polynomial_l1_norm_height_bounds_and_derivations β' ≤ 2 ^ (δ ^ 1530) ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations (α * triangular_action_conditions + β' * index_three) ≤ 2 ^ (δ ^ 1530)

def valuation_approximation_inequality_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.graded_valuation_witt_vectors w y q (T' + μ) →
      Core.adic_abv_on_spectrum w (((T' + μ).factorial : F) * aeval (append_five y q) (auxiliary_poly_mu_c μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).eval₂ (ev (append_five y q)) (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T'

def valuation_transfer_via_polynomial : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → sc_extended_class), (∀ i, aeval ξ (lam i) = append_five y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N eigenvector_equation : Polynomial sc_extended_class) (α β' : sc_extended_class), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      homogeneous_eval_valuation_height_main eigenvector_equation ξ ((q 0 - y 0) ^ μ) (aeval (append_five y q) (auxiliary_poly_mu_c μ c)) = 0 →
      Core.adic_abv_on_spectrum w (((T' + μ).factorial : F) * aeval (append_five y q) (auxiliary_poly_mu_c μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).eval₂ (ev (append_five y q)) (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T' →
      Core.adic_abv_on_spectrum w (((auxiliary_polynomial_construction_valuation_height_main lam μ T' c N eigenvector_equation α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T'

def main_valuation_bound_conclusion_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → sc_extended_class), 1024 ≤ K → K ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N eigenvector_equation : Polynomial sc_extended_class) (α β' : sc_extended_class), c ≤ 3 * δ ^ 24 →
      lead_condition w (N.coeff 0) → N.natDegree ≤ height_bound_definition δ →
      (∀ i, (N.coeff i).vars ⊆ fin_lt_prefix_10 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (eigenvector_equation.coeff n).vars ⊆ fin_lt_prefix_10 z) → (∀ n ≤ eigenvector_equation.natDegree, (eigenvector_equation.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (eigenvector_equation.natDegree + 1), mv_polynomial_l1_norm_height_bounds_and_derivations (eigenvector_equation.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ fin_lt_prefix_10 z → β'.vars ⊆ fin_lt_prefix_10 z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      mv_polynomial_l1_norm_height_bounds_and_derivations α ≤ 2 ^ (δ ^ 1530) → mv_polynomial_l1_norm_height_bounds_and_derivations β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * eigenvector_equation.leadingCoeff).vars ⊆ fin_lt_prefix_10 (z - 1) →
      0 < (α * N.coeff 0 + β' * eigenvector_equation.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * eigenvector_equation.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' zero_pos_def : ℕ, 1 ≤ zero_pos_def ∧ T' = K * zero_pos_def ∧ T' ≤ δ ^ 673 ∧
        ∃ symplectic_structure : sc_extended_class, symplectic_structure ≠ 0 ∧ symplectic_structure.vars ⊆ fin_lt_prefix_10 z ∧ symplectic_structure.totalDegree ≤ zero_pos_def ∧
          bound_predicate (bind₁ (minus_endomorphism w c1) symplectic_structure) (mf_from_embedding_finsupp δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.adic_abv_on_spectrum p (((auxiliary_polynomial_construction_valuation_height_main lam (delta_pow_28 δ) T' c N eigenvector_equation α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.adic_abv_on_spectrum p (q 0 - y 0) ^ T' →
            Core.adic_abv_on_spectrum p (aeval ξ symplectic_structure) ≤ Core.adic_abv_on_spectrum p (q 0 - y 0) ^ T'

def height_sum_bound_valuation_height_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → sc_extended_class), inverse_polynomial_pair δ lam mu → (∀ i, aeval ξ (lam i) = append_five y q i) →
    ∀ (K zero_pos_def T' : ℕ) (symplectic_structure : sc_extended_class) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ zero_pos_def → T' = K * zero_pos_def → symplectic_structure.totalDegree ≤ zero_pos_def → bound_predicate symplectic_structure (mf_from_embedding_finsupp δ) →
      aeval ξ symplectic_structure ≠ 0 → (∀ w ∈ S, Core.adic_abv_on_spectrum w (aeval ξ symplectic_structure) ≤ Core.adic_abv_on_spectrum w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.concat_five_vectors y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (mf_from_embedding_finsupp δ : ℝ)

def final_height_dichotomy : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), good_function_structure_probabilistic_independence_bounds y → good_function_structure_probabilistic_independence_bounds q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → sc_extended_class),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → full_solution_conditions (append_five y q) z δ ξ lam mu m → good_hypothesis z δ ξ →
      (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) →
        weighted_sum_sieve_parameters_and_approximation (y 0) ≤ (Core.bounded_by_rho K : ℝ) ∨ Core.torus_chart_compatibility y (Core.bounded_by_rho K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.bounded_by_rho K, Core.graded_valuation_witt_vectors w y q T) →
            ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.concat_five_vectors y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.bounded_by_rho K : ℝ)

theorem main_theorem_valuation_height_main_2 (h2 : grid_pair) (h5 : final_height_dichotomy) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, h_symplectic_hypothesis, h_delta_lower_bound, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (append_five y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m h_symplectic_hypothesis h_delta_lower_bound hS hG hlm hm

end

end elliptic_torsion_conjecture.X
