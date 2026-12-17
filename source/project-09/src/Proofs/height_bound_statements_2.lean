import Proofs.shifted_poly_evaluation

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module Height effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

def auxiliary_inequality_statement : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (if_then_pick : bounded_composition_main_development q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.auxiliary_polynomial_properties ρ z → (∀ j, busemann_retraction_structure ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (mv_polynomial_coefficient_matrix fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (log_deriv_pairing s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det
    let R := Fintype.card (bounded_composition_main_development q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (weighted_minor_determinant Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def height_bound_statement_main_development : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.auxiliary_polynomial_properties ρ z → (∀ j, busemann_retraction_structure ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ auxiliary_log_height_bound Λ z y +
        q * a / (N₀ + a * s.m) * (log_height_of_polynomial_family s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def hypothesis_chain_for_main_main_development : Prop :=
  radical_ideal_variables → homogeneity_property_main_development → injectivity_property → linear_independent_determinant_nonzero → homogeneous_decomposition_property_sigma_ideal_homogeneous_decomposition_2 → homogeneous_spanning_set_has_nonsingular_submatrix_main_development_3 → auxiliary_inequality_statement →
    product_absolute_values_2 → height_bound_statement_main_development

def final_proposition : Prop := resultant_cons_evaluation → height_bound_statement_main_development → finite_places_bijection → lift_growth_iteration → decomposition_data_divisor_weight_renamings.main_development

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
