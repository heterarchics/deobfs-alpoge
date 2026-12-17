import Mathlib
import Proofs.analytic_section_surjectivity
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open MvPolynomial

private lemma eval_homogeneous_scalar_mul_gaussian_theta_transformations {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def product_of_variables_symmetric_matrix_foundation (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ := ∏ i ∈ T, X i

private lemma product_of_variables_is_homogeneous_symmetric_matrix_foundation (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) :
    (product_of_variables_symmetric_matrix_foundation T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [product_of_variables_symmetric_matrix_foundation] using h

private lemma eval_product_of_variables_equals_theta_transformation (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (τ : valuation_ring_structure g) :
    eval (rational_theta_series M τ) (product_of_variables_symmetric_matrix_foundation T) = chi_extended M T τ := by
  simp [product_of_variables_symmetric_matrix_foundation, chi_extended, map_prod]

private def extended_monomial (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (K : ℕ) (d : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) →₀ ℕ) :
    MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * product_of_variables_symmetric_matrix_foundation T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma extended_monomial_homogeneity (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (extended_monomial c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((product_of_variables_is_homogeneous_symmetric_matrix_foundation T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [extended_monomial]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma eval_extended_monomial (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) {K : ℕ}
    {d : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : upper_triangle_function g}
    (h₀ : rational_theta_series M (sym v) c₀ ≠ 0) (hχ : chi_extended M T (sym v) ≠ 0) :
    eval (rational_theta_series M (sym v)) (extended_monomial c₀ T K d) =
      (rational_theta_series M (sym v) c₀ * chi_extended M T (sym v)) ^ K * ∏ j, coordinate_function_symmetric_matrix_foundation M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [extended_monomial, map_mul, map_pow, map_prod, eval_X, eval_product_of_variables_equals_theta_transformation,
    Fintype.prod_option, coordinate_function_symmetric_matrix_foundation, Option.elim, boltzmann_factor, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def polynomial_lift_symmetric_matrix_foundation (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ) :
    MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * extended_monomial c₀ T f.totalDegree d

private lemma support_degree_bound_symmetric_matrix_foundation {f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ} {d : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma polynomial_lift_homogeneity (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ) :
    (polynomial_lift_symmetric_matrix_foundation c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (extended_monomial_homogeneity c₀ hT (support_degree_bound_symmetric_matrix_foundation hd).1 (support_degree_bound_symmetric_matrix_foundation hd).2).C_mul _

private lemma eval_polynomial_lift_scaling_formula (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))
    (f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ) {v : upper_triangle_function g}
    (h₀ : rational_theta_series M (sym v) c₀ ≠ 0) (hχ : chi_extended M T (sym v) ≠ 0) :
    eval (rational_theta_series M (sym v)) (polynomial_lift_symmetric_matrix_foundation c₀ T f) =
      (rational_theta_series M (sym v) c₀ * chi_extended M T (sym v)) ^ f.totalDegree * eval (coordinate_function_symmetric_matrix_foundation M c₀ T v) f := by
  rw [polynomial_lift_symmetric_matrix_foundation, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, eval_extended_monomial c₀ T (support_degree_bound_symmetric_matrix_foundation hd).1 (support_degree_bound_symmetric_matrix_foundation hd).2 h₀ hχ]
  ring

theorem polynomial_separation_main_result : compactness_and_coefficient_bounds := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (rational_theta_series M τ) (X c₀ * product_of_variables_symmetric_matrix_foundation T * polynomial_lift_symmetric_matrix_foundation c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (product_of_variables_is_homogeneous_symmetric_matrix_foundation T)).mul
        (polynomial_lift_homogeneity c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v ratio_le_sum_cross => ?_⟩
    simp only [map_mul, eval_X, eval_product_of_variables_equals_theta_transformation]
    by_cases h : rational_theta_series M (sym v) c₀ ≠ 0 ∧ chi_extended M T (sym v) ≠ 0
    · have hv' : v ∈ product_finite_type M c₀ T := ⟨ratio_le_sum_cross, h⟩
      rw [eval_polynomial_lift_scaling_formula c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ product_finite_type M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v ratio_le_sum_cross => ?_⟩
    have h₀ : rational_theta_series M (sym v) c₀ ≠ 0 := ratio_le_sum_cross.2.1
    have hx : coordinate_function_symmetric_matrix_foundation M c₀ T v ∘ some = (rational_theta_series M (sym v) c₀)⁻¹ • rational_theta_series M (sym v) := by
      funext c
      simp [coordinate_function_symmetric_matrix_foundation, boltzmann_factor, div_eq_inv_mul]
    rw [eval_rename, hx, eval_homogeneous_scalar_mul_gaussian_theta_transformations hP]
    simp [h₀]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
