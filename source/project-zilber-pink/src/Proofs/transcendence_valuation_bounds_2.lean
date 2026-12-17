import Proofs.iterated_power_tower
import Proofs.bounded_coeff_degree_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open MvPolynomial

def bounded_degree_extension_property_transcendence_valuation_bounds : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ presentation_data_descent_data_frobenius_lifting S X (X ^ C) T ξ ev N
def nonvanishing_or_extension_property_transcendence_valuation_bounds : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ presentation_data_descent_data_frobenius_lifting S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, integer_matrix_properties Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def derivation_transcendence_bound_transcendence_valuation_bounds : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → lattice_reindexing_linear_maps T u X (2 ^ X) → degree_2 T u ≤ X →
    integer_matrix_properties q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    lattice_reindexing_linear_maps T (tau_difference_formula T u ^ (2 * Λ.card) * avg_det δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def valuation_subring_bound_transcendence_valuation_bounds : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (units_subgroup : IntermediateField (kernel_sub T) L) (B : Finset (units_subgroup →ₐ[kernel_sub T] L)),
    units_subgroup = IntermediateField.adjoin (kernel_sub T) (Set.range x) → Module.finrank (kernel_sub T) units_subgroup = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, lattice_reindexing_linear_maps T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    good_element_structure_valuation_integral_closure_convergence T units_subgroup (T 0 * aeval T J) → Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X 0) O → truncation_cone_approximation O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : units_subgroup, ψ ≠ 0 ∧ lattice_reindexing_linear_maps T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
