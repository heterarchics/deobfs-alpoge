import Proofs.integral_closure_height

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open MvPolynomial IntermediateField
structure auxiliary_structure_for_number_field_approximation (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integral_closure_of_multivariate_polys s
  hΘ : bounded_growth_embeddings X b Θ ∧ (minpoly (mv_polynomial_int s) Θ).natDegree ≤ b
  χ : integral_closure_of_multivariate_polys s →+* ℂ
  hχ : ∀ i, χ (poly_to_integral_closure_map (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integral_closure_of_multivariate_polys s
  hy : ∀ i, (y i : algebraic_closure_rational_function s) ∈ (fraction_ring_mv_poly_int s)⟮(Θ : algebraic_closure_rational_function s)⟯ ∧ bounded_growth_embeddings X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integral_closure_of_multivariate_polys s
  hζ : (ζ : algebraic_closure_rational_function s) ∈ (fraction_ring_mv_poly_int s)⟮(Θ : algebraic_closure_rational_function s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : algebraic_closure_rational_function s) / g₀) P = ((poly_to_integral_closure_map (MvPolynomial.X j) : integral_closure_of_multivariate_polys s) : algebraic_closure_rational_function s)

def height_bound_property_height_bound_monomial_system (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (auxiliary_structure_for_number_field_approximation X (G b) s d S.restrict_evaluation_to_finset fun i => σ i x₀)

structure auxiliary_ring_structure (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integral_closure_of_multivariate_polys s)
    (f : Φ → (fraction_ring_mv_poly_int s)⟮(Θ : algebraic_closure_rational_function s)⟯) where
  dl : mv_polynomial_int s
  δ : mv_polynomial_int s
  el : Φ → Polynomial (mv_polynomial_int s)
  small : size_constraints X b dl ∧ size_constraints X b δ ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (minpoly (mv_polynomial_int s) Θ) ∧
    ∀ φ, poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (el φ) ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (minpoly (mv_polynomial_int s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((poly_to_integral_closure_map dl : integral_closure_of_multivariate_polys s) : algebraic_closure_rational_function s) * (f φ : algebraic_closure_rational_function s) =
    (Polynomial.aeval Θ (el φ) : integral_closure_of_multivariate_polys s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (fraction_ring_mv_poly_int s)⟮(Θ : algebraic_closure_rational_function s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = variable_in_intermediate_field _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (tiling_type : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mv_polynomial_int s) Θ).eval₂ (aeval T').toRingHom tiling_type = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom tiling_type) →
    IsUnit ((minpoly (mv_polynomial_int s) Θ).derivative.eval₂ (aeval T').toRingHom tiling_type) ∧
    (∀ φ, (minpoly (mv_polynomial_int s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom tiling_type) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integral_closure_of_multivariate_polys s →+* ℂ, χ (poly_to_integral_closure_map δ) ≠ 0 → ∀ φ,
    ((minpoly (mv_polynomial_int s) (Polynomial.aeval Θ (el φ))).map (χ.comp poly_to_integral_closure_map)).Separable ∧
    ∀ c, ((minpoly (mv_polynomial_int s) (Polynomial.aeval Θ (el φ))).map (χ.comp poly_to_integral_closure_map)).IsRoot c →
      ∃ ϑ, ((minpoly (mv_polynomial_int s) Θ).map (χ.comp poly_to_integral_closure_map)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp poly_to_integral_closure_map) ϑ

def option_elim_eval_number_field_height_closure {s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} {type_e : Type} (v : type_e → K) (β : Fin s → Option type_e)
    (i : Fin s) : K :=
  (β i).elim (variable_in_intermediate_field K i) v

def charpoly_splits_over_complex : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def charpoly_implies_main_theorem : Prop := charpoly_splits_over_complex → minimal_bound_exists_2 height_bound_general_case

def main_theorem_height_closure_implication : Prop :=
  polynomial_height_closure_props → integral_element_height_closure_props → dual_number_derivation → root_height_bound_number_field_height_closure → root_factorization_lift → root_existence_lift → height_coefficient_bound_algebraic_height_bounds_5 →
      field_element_height_bounds →
    minimal_bound_exists_2 step_down_property

end multivariate_polynomial_homogeneous.number_field_height_closure
