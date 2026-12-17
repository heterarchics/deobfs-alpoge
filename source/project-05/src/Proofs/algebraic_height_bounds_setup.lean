module
public import Proofs.bounded_poly_mobius_data

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial IntermediateField

abbrev mv_poly_over_int (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev fraction_ring_of_mv_poly_algebraic_height_bounds_5 (s : ℕ) := FractionRing (mv_poly_over_int s)
abbrev algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 (s : ℕ) := AlgebraicClosure (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)
abbrev integral_closure_of_poly_in_alg_closure (s : ℕ) := integralClosure (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)
abbrev intermediate_field_algebraic_height_bounds_5 (s : ℕ) := IntermediateField (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)

abbrev poly_to_integral_closure_map {s : ℕ} : mv_poly_over_int s →+* integral_closure_of_poly_in_alg_closure s := algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)

def variable_in_intermediate_field {s : ℕ} (K : intermediate_field_algebraic_height_bounds_5 s) (i : Fin s) : K :=
  algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X i))

def bounded_growth_embeddings (X b : ℕ) {s : ℕ} (y : integral_closure_of_poly_in_alg_closure s) : Prop :=
  ∀ (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (poly_to_integral_closure_map (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b

def has_bounded_ratio_representation (X b : ℕ) {s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} (f : K) : Prop :=
  ∃ y z : integral_closure_of_poly_in_alg_closure s, (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ K ∧ (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ K ∧ bounded_growth_embeddings X b y ∧ bounded_growth_embeddings X b z ∧ z ≠ 0 ∧
    (f : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * z = y

structure dual_basis_derivations_algebraic_height_bounds_5 {s : ℕ} (K : intermediate_field_algebraic_height_bounds_5 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (variable_in_intermediate_field K j) = if i = j then 1 else 0

def dual_basis_derivations_algebraic_height_bounds_5.det {s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det

def mv_polynomial_height_axioms : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (choice_admissibility X a P → a ≤ b → choice_admissibility X b P) ∧ (choice_admissibility X b P → choice_admissibility X b (-P)) ∧
    (choice_admissibility X a P → choice_admissibility X b P' → choice_admissibility X (max a b + 1) (P + P')) ∧
    (choice_admissibility X a P → choice_admissibility X b P' → choice_admissibility X (a + b) (P * P')) ∧
    (∀ i, choice_admissibility X b P → choice_admissibility X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), choice_admissibility X a P → (∀ i, choice_admissibility X b (Q i)) → choice_admissibility X (a + a * b) (aeval Q P)

def height_axiom_system_algebraic_height_and_house_bound : Prop :=
  ∀ (s X a b : ℕ) (y y' : integral_closure_of_poly_in_alg_closure s), 2 ≤ X →
    (bounded_growth_embeddings X a y → a ≤ b → bounded_growth_embeddings X b y) ∧ (bounded_growth_embeddings X b y → bounded_growth_embeddings X b (-y)) ∧
    (bounded_growth_embeddings X a y → bounded_growth_embeddings X b y' → bounded_growth_embeddings X (max a b + 1) (y + y')) ∧
    (bounded_growth_embeddings X a y → bounded_growth_embeddings X b y' → bounded_growth_embeddings X (a + b) (y * y')) ∧
    (∀ P : mv_poly_over_int s, choice_admissibility X b P → bounded_growth_embeddings X b (poly_to_integral_closure_map P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → integral_closure_of_poly_in_alg_closure s), choice_admissibility X a P → (∀ i, bounded_growth_embeddings X b (v i)) →
      bounded_growth_embeddings X (a + a * b) (aeval v P)) ∧
    ∀ (φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s ≃ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (hφ : IsIntegral (mv_poly_over_int s) (φ y)), bounded_growth_embeddings X b y →
      bounded_growth_embeddings X b (⟨φ y, hφ⟩ : integral_closure_of_poly_in_alg_closure s)

def dual_number_derivation : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : integral_closure_of_poly_in_alg_closure s →+* ℂ, ∀ i, χ (poly_to_integral_closure_map (MvPolynomial.X i)) = t i

def root_height_bound_algebraic_height_bounds_5_2 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (integral_closure_of_poly_in_alg_closure s)) (y : integral_closure_of_poly_in_alg_closure s), 2 ≤ X → q.Monic → (∀ k, bounded_growth_embeddings X b (q.coeff k)) →
    q.IsRoot y → bounded_growth_embeddings X (b + 1) y

def root_factorization_lift : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (integral_closure_of_poly_in_alg_closure s)) (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → integral_closure_of_poly_in_alg_closure s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def root_existence_lift : Prop :=
  ∀ (s : ℕ) (q : Polynomial (integral_closure_of_poly_in_alg_closure s)) (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def height_coefficient_bound_algebraic_height_bounds_5 : Prop :=
  ∀ (X b s : ℕ) (P : mv_poly_over_int s), 2 ≤ X → bounded_growth_embeddings X b (poly_to_integral_closure_map P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ choice_admissibility X (b + s * b) P

def dft_coefficient_extraction_and_bounds : Prop := dual_number_derivation → height_coefficient_bound_algebraic_height_bounds_5

def number_field_height_bounds_algebraic_height_bounds_5 : Prop :=
  ∀ (X b N s : ℕ) (K : intermediate_field_algebraic_height_bounds_5 s) [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K] (y : integral_closure_of_poly_in_alg_closure s) (hy : (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ K),
    2 ≤ X → Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K ≤ N → bounded_growth_embeddings X b y →
    poly_of_mv_poly_bounded_algebraic_height_bounds_5 X ((s + 1) * (N * b + N)) (minpoly (mv_poly_over_int s) y) ∧ (minpoly (mv_poly_over_int s) y).natDegree ≤ N ∧
    (∃ P : mv_poly_over_int s, algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) P = Algebra.trace (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K ⟨y, hy⟩ ∧ bounded_growth_embeddings X (b + N) (poly_to_integral_closure_map P)) ∧
    ∃ (P : mv_poly_over_int s) (y' : integral_closure_of_poly_in_alg_closure s), (y' : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ K ∧ poly_to_integral_closure_map P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      bounded_growth_embeddings X (2 * (N * b + N)) (poly_to_integral_closure_map P) ∧ bounded_growth_embeddings X (2 * (N * b + N)) y'

def separable_discriminant_bound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integral_closure_of_poly_in_alg_closure s), 2 ≤ X → s ≤ b → bounded_growth_embeddings X b Θ → (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b →
    ∃ ν : mv_poly_over_int s, ν ≠ 0 ∧ choice_admissibility X (G b) ν ∧
      (∃ e : Polynomial (mv_poly_over_int s),
        Polynomial.aeval Θ (minpoly (mv_poly_over_int s) Θ).derivative * Polynomial.aeval Θ e = poly_to_integral_closure_map (ν ^ 2)) ∧
      ∀ y : integral_closure_of_poly_in_alg_closure s, (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ → bounded_growth_embeddings X b y →
        ∃ e : Polynomial (mv_poly_over_int s), poly_of_mv_poly_bounded_algebraic_height_bounds_5 X (G b) e ∧ poly_to_integral_closure_map ν * y = Polynomial.aeval Θ e

def number_field_derivation_existence : Prop :=
  ∀ (s : ℕ) (K : intermediate_field_algebraic_height_bounds_5 s) [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K], Nonempty (dual_basis_derivations_algebraic_height_bounds_5 K)

def laurent_series_derivative : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def height_bound_arithmetic (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : intermediate_field_algebraic_height_bounds_5 s) [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K] (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K), 2 ≤ X → s ≤ b →
    Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K ≤ b →
    (∀ f : K, has_bounded_ratio_representation X b f → has_bounded_ratio_representation X b f⁻¹ ∧ ∀ i, has_bounded_ratio_representation X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, has_bounded_ratio_representation X b (v a)) → has_bounded_ratio_representation X (G b) (𝒟.det v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b → (∀ i, has_bounded_ratio_representation X b (v i)) →
      choice_admissibility X b P → has_bounded_ratio_representation X (G b) (aeval v P)

def implicit_function_height_bound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integral_closure_of_poly_in_alg_closure s) (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) (v : Option (Fin s) → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯)
    (j : Fin s), 2 ≤ X → s ≤ b → bounded_growth_embeddings X b Θ → (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b → (∀ o, has_bounded_ratio_representation X b (v o)) →
    𝒟.det (fun i => v (some i)) ≠ 0 → 𝒟.det (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, choice_admissibility X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧ aeval v (pderiv (some j) P) ≠ 0

def integral_height_implies_number_field_bounds : Prop := height_axiom_system_algebraic_height_and_house_bound → height_coefficient_bound_algebraic_height_bounds_5 → number_field_height_bounds_algebraic_height_bounds_5

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
