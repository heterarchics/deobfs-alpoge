module
public import Proofs.vojta_height_conjectures
public import Proofs.valuation_log_sum_conditions
public import Proofs.rational_distance_vojta

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def coprime_pair_height_bounds : Prop :=
  ∀ (f : ℤ[X]) (z : ℂ), f.Monic → aeval z f = 0 → (∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ ‖z‖) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ ∧
      finrank ℚ F ≤ f.natDegree ∧ aeval α f = 0 ∧ house (α : F) = ‖z‖

def discriminant_bound_via_house : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ →
    log |(discr F : ℝ)| ≤ (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) - 1) * log (2 * max 1 (house (α : F)))

def house_height_lower_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), log (house x) / finrank ℚ F ≤ ht x

def height_upper_bound_by_house : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : 𝓞 F), ht (y : F) ≤ log (max 1 (house (y : F)))

def house_aeval_triangle_inequality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℤ[X]) (x : F),
    house (aeval x p) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * house x ^ k

def monic_coefficient_bound_by_root_radius : Prop :=
  ∀ (f : ℤ[X]) (R : ℝ), f.Monic → 0 ≤ R → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R) →
    ∀ k : ℕ, k ≤ f.natDegree → |(f.coeff k : ℝ)| ≤ (f.natDegree.choose k : ℝ) * R ^ (f.natDegree - k)

def height_one_spectrum_doubling : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (f : ℤ[X]) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)),
    aeval α f = 0 → f.eval i ≠ 0 → squarefree_2 (f.eval i) → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {aeval α (derivative f)} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def height_one_spectrum_factor_doubling : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (ψ : (𝓞 F)[X]) (f : ℤ[X]) (u r : ℕ) (i y : ℤ)
    (v : HeightOneSpectrum (𝓞 F)), f.map (Int.castRingHom (𝓞 F)) = (X - Polynomial.C α) ^ u * ψ → 1 ≤ u → u < r →
    f.eval i = y ^ r → f.eval i ≠ 0 → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {ψ.eval α} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def naive_height_bound_with_exceptional_set : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α β : 𝓞 F) (J : ℕ), β ≠ 0 → (∀ i : ℕ, i < J → α ≠ (i : 𝓞 F)) →
    (∀ i : ℕ, i < J → ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
      v.asIdeal ∣ Ideal.span {β} ∨ v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}) →
    defect_sum (falling_factorial_polynomial J) (α : F) ≤ J * (ht (α : F) + log (2 * J)) / 2 + ht (β : F)

def root_bound_for_separable_monic_with_height_one_values : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ squarefree_2 (f.eval (i : ℤ))) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def root_bound_for_monic_with_perfect_power_values : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def bounded_coefficients_implies_finite_height_one_test : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ squarefree_2 (f.eval (i : ℤ))) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → squarefree_2 (f.eval (i : ℤ))

def bounded_coefficients_implies_perfect_power_form : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
      (∀ i : ℕ, i < M → ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + Polynomial.C c) ^ r

def theorem_a_hypothesis_chain : Prop :=
  sublinear_error_vojta_conjecture → coprime_pair_height_bounds → discriminant_bound_via_house → house_height_lower_bound → height_upper_bound_by_house → house_aeval_triangle_inequality → monic_coefficient_bound_by_root_radius →
    height_one_spectrum_doubling → naive_height_bound_with_exceptional_set → root_bound_for_separable_monic_with_height_one_values

def theorem_b_hypothesis_chain : Prop :=
  sublinear_error_vojta_conjecture → coprime_pair_height_bounds → discriminant_bound_via_house → house_height_lower_bound → height_upper_bound_by_house → house_aeval_triangle_inequality → monic_coefficient_bound_by_root_radius →
    height_one_spectrum_factor_doubling → naive_height_bound_with_exceptional_set → root_bound_for_monic_with_perfect_power_values

def corollary_a_from_root_bound_and_finiteness : Prop := root_bound_for_separable_monic_with_height_one_values → monic_coefficient_bound_by_root_radius → bounded_coefficients_implies_finite_height_one_test → monic_polynomial_evaluation_nonrepresentability

def corollary_b_from_perfect_power_root_bound_and_finiteness : Prop := root_bound_for_monic_with_perfect_power_values → monic_coefficient_bound_by_root_radius → bounded_coefficients_implies_perfect_power_form → monic_power_detection

def main_implication_2 : Prop := monic_polynomial_evaluation_nonrepresentability → quadratic_recurrence_characterization

def is_algebraic_set (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def has_sqrt_k_form (k : ℚ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def sqrt_k_decomposition_exists_valuation_height_bounds_5_2 : Prop :=
  ∀ S : Set ℂ, pairwise_rational_distance S → 0 ∈ S → 1 ∈ S → (∃ z ∈ S, z.im ≠ 0) →
    ∃ k : ℚ, 0 < k ∧ has_sqrt_k_form k S

def sqrt_k_implies_algebraic : Prop :=
  sqrt_k_decomposition_exists_valuation_height_bounds_5_2 →
    (∀ k : ℚ, 0 < k → ∀ S : Set ℂ, pairwise_rational_distance S → 0 ∈ S → 1 ∈ S → has_sqrt_k_form k S → is_algebraic_set S) →
    ∀ S : Set ℂ, pairwise_rational_distance S → is_algebraic_set S

def number_field_sqrt_k_embedding : Prop :=
  ∀ k : ℚ, 0 < k → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) ∧ (∀ x, σ x = x → ∃ q : ℚ, x = q) ∧
      ∀ a b : ℚ, ∃ x : K, τ x = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def resultant_degree_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] (p : Fin 100 → K × K), ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ 13 ∧
    ∀ j, MvPolynomial.eval ![(p j).1, (p j).2] P = 0

def height_balls_finite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), {x : K | ht x ≤ B}.Finite

def pairwise_square_norm {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, ∃ t : ℚ, (z - w) * σ (z - w) = (t : K) ^ 2

def height_bound_on_curve_complement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (T : Set K) (p : Fin 100 → K)
    (P : MvPolynomial (Fin 2) K) (f : ℚ[X]) (A : Finset K),
    pairwise_square_norm σ T → (∀ j, p j ∈ T) → Function.Injective p → P ≠ 0 → P.totalDegree ≤ 13 →
    (∀ j, MvPolynomial.eval ![p j, σ (p j)] P = 0) →
    A = Finset.univ.image p ∪ Finset.univ.image (fun j => σ (p j)) →
    f.map (algebraMap ℚ K) = ∏ a ∈ A, (X - Polynomial.C a) →
    ∃ c₀ : ℝ, ∀ z ∈ T, z ∉ A → MvPolynomial.eval ![z, σ z] P ≠ 0 →
      defect_sum f z ≤ ((f.natDegree : ℝ) - 22) * ht z + c₀

def finite_nonvanishing_set_valuation_height_bounds_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → pairwise_square_norm σ T →
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z ∈ T | MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite

def main_chain_1 : Prop := linear_error_vojta_conjecture → resultant_degree_bounds_3 → height_balls_finite → height_bound_on_curve_complement → finite_nonvanishing_set_valuation_height_bounds_5

def algebraic_from_number_field : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ) (S : Set ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) → S ⊆ Set.range τ →
    (∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z : K | τ z ∈ S ∧ MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite) →
    is_algebraic_set S

def main_chain_2 : Prop :=
  rational_distance_set_implies_polynomial_vanishing → sqrt_k_decomposition_exists_valuation_height_bounds_5_2 → sqrt_k_implies_algebraic → number_field_sqrt_k_embedding → finite_nonvanishing_set_valuation_height_bounds_5 → algebraic_from_number_field → nonzero_poly_vanishing_on_set

end valuation_height_bounds_4
