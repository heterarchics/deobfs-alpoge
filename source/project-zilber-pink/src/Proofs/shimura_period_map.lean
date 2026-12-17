import Proofs.automorphic_transfer_framework
import Proofs.axiom_bundle_chains

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic
open Matrix Complex almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (matrix_over triplet_structure multiplicative_submultiplicative omega_is_good tau_matrix extract_row_from_torus)
open theta_series_lie_algebra (extended_siegel_domain at_5 delta_i low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def germ_bijection_existence : Prop := theta_series_lie_algebra.set_indicator_representation fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (Γ : Subgroup (gl_int n)) (ε : triplet_structure (g + r) → vec_2 n ℂ),
  μ₀ ∈ special_mu_set D ∧ galois_scheme_definitions D μ₀ Γ ∧ Set.BijOn ε (extended_siegel_domain g r) (affine_set D μ₀) ∧ good_dim D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T)) ∧
  (∀ W ⊆ extended_siegel_domain g r, theta_series_lie_algebra.ring_like_structure_on_relation (extended_siegel_domain g r) 𝒟.theta_specialization W ↔ theta_series_lie_algebra.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.is_toric_image_set S → S ⊆ extended_siegel_domain g r ∧ schneider_transcendence_height D μ₀ Γ (ε '' S)) ∧ ∀ S', schneider_transcendence_height D μ₀ Γ S' → ∃ S, 𝒟.is_toric_image_set S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : theta_series_lie_algebra.Sub r) (D : theta_structure_torus_fourier_theta_series n) (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ)
structure rho_structure : Prop where
  inj : Function.Injective ρ
  height_range_card : ∀ A, theta_series_lie_algebra.is_block_upper_triangular A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = cast_vec_int_to_rat b) ↔ ∃ B, ρ x = omega_is_good B
  commutator_x : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -theta_series_lie_algebra.central_element g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ theta_series_lie_algebra.pair_well_formed g 𝔲
def rank_in_subset (K : Type) [Field K] : vec_2 n K →ₗ[K] matrix_over (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def shift_le_x (T : triplet_structure (g + r)) (μ : vec_2 n ℂ) : Prop := T ∈ extended_siegel_domain g r ∧ theta_series_lie_algebra.to_onnf_abbrev T = (2 * I) • rank_in_subset ρ ℂ μ
def local_data_structure_p_adic_valuation_galois_2 (K : Type) [Field K] (p : matrix_over (g + r) K) (a : sq_matrix n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, rank_in_subset ρ K (a *ᵥ x) * p = p * rank_in_subset ρ K x
def structure_dominance_transitive_closure (Λ : Subgroup (multiplicative_submultiplicative (g + r))) (Γ : Subgroup (gl_int n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, local_data_structure_p_adic_valuation_galois_2 ρ ℚ (omega_is_good β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, local_data_structure_p_adic_valuation_galois_2 ρ ℚ (omega_is_good β.1) (γ.1.map Int.cast)
end
def property_holds_on_set (Q : ∀ {n g r : ℕ}, theta_series_lie_algebra.Sub r → theta_structure_torus_fourier_theta_series n → (vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) → triplet_structure (g + r) → vec_2 n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, rho_structure 𝔲 D ρ → shift_le_x ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def existence_of_period_map : Prop := ∀ g r (𝔲 : theta_series_lie_algebra.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ), rho_structure 𝔲 D ρ
def theta_functoriality : Prop := ∀ n g r (𝔲 : theta_series_lie_algebra.Sub r) (D : theta_structure_torus_fourier_theta_series n) (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ), rho_structure 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (rank_in_subset ρ K) ∧
    (∀ A, (∃ x, rank_in_subset ρ K x = A) ↔ ∃ c a v S, matrix_quadratic_form_bounds.anti_commutes_with_J a ∧ S.IsSymm ∧ A = theta_series_lie_algebra.submodule_of_sub c a v S) ∧
    (∀ x y, rank_in_subset ρ K (ad D.L K x *ᵥ y) = rank_in_subset ρ K x * rank_in_subset ρ K y - rank_in_subset ρ K y * rank_in_subset ρ K x) ∧
    (∀ x, x ∈ to_onnf_abbrev D.L D.w K 0 ↔ ∃ c a, rank_in_subset ρ K x = theta_series_lie_algebra.submodule_of_sub c a 0 0) ∧ (∀ x, x ∈ to_onnf_abbrev D.L D.w K 1 ↔ ∃ v, rank_in_subset ρ K x = theta_series_lie_algebra.submodule_of_sub 0 0 v 0) ∧
    ∀ x, x ∈ to_onnf_abbrev D.L D.w K 2 ↔ ∃ S, rank_in_subset ρ K x = theta_series_lie_algebra.submodule_of_sub 0 0 0 S
def hodge_locus_property : Prop := property_holds_on_set fun _ D ρ _ μ₀ => μ₀ ∈ special_mu_set D ∧ ∀ μ, μ ∈ affine_set D μ₀ ↔ ∃ T, shift_le_x ρ T μ
def real_periodicity_property : Prop := property_holds_on_set fun _ D ρ T₀ μ₀ => (∀ p a, local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a → preserves_structure D μ₀ a) ∧
  (∀ T μ, shift_le_x ρ T μ → (at_5 T).map im = (at_5 T₀).map im → ∃ p a, local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, preserves_structure D μ₀ a → ∀ T μ T', shift_le_x ρ T μ → shift_le_x ρ T' (a.map ofReal *ᵥ μ) → (at_5 T').map im = (at_5 T).map im
def degree_bound_or_galois : Prop := property_holds_on_set fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (multiplicative_submultiplicative (g + r)), (∀ β ∈ Λ, theta_series_lie_algebra.fixes_low_vectors β) →
  (∃ G : Finset (multiplicative_submultiplicative (g + r)), ∀ β, theta_series_lie_algebra.fixes_low_vectors β → ∃ β' ∈ G, theta_series_lie_algebra.fixes_low_vectors β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, galois_scheme_definitions D μ₀ Γ ∧ structure_dominance_transitive_closure ρ Λ Γ
def dimension_and_determinant_identity : Prop := ∀ (G N : ℕ) (l : triplet_structure G →ₗ[ℂ] vec_2 N ℂ) (l' : vec_2 N ℂ →ₗ[ℂ] triplet_structure G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : triplet_structure G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : triplet_structure G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def growth_bound_analytic_matrix_symplectic : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ‖matrix_quadratic_form_bounds.rational_theta_series M τ‖ ≤ C * (1 + ∑ i, ∑ j, |matrix_quadratic_form_bounds.cast_to_complex τ i j|) ^ N
def analytic_torsor_property : Prop := property_holds_on_set fun {n g r} _ D ρ _ μ₀ => good_dim D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : triplet_structure (g + r) → period_domain_seminorm_axiom_bundle D μ₀) (t : period_domain_seminorm_axiom_bundle D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, shift_le_x ρ T μ → matrix_factorization_of_submodule D μ₀ μ (B T) ∧ (∀ F, matrix_factorization_of_submodule D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : sq_matrix n ℂ) T', local_data_structure_p_adic_valuation_galois_2 ρ ℂ p a → shift_le_x ρ T' (a *ᵥ μ) → ∃ (d : triplet_structure (g + r)) (y : sq_matrix (good_dim D μ₀) ℂ), p * extract_row_from_torus T = extract_row_from_torus T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def minimal_model_quantifier (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : theta_series_lie_algebra.Sub r), theta_structure_torus_fourier_theta_series n → (vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) → vec_2 n ℂ → Subgroup (gl_int n) → Prop) : Prop :=
  property_holds_on_set fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯 → structure_dominance_transitive_closure ρ (theta_series_lie_algebra.star_preserves_lie_bracket g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def zero_sum_existence : Prop := minimal_model_quantifier fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ eval_family_on_support D μ₀ Γ,
  theta_series_lie_algebra.ring_like_structure_on_relation (extended_siegel_domain g r) (matrix_quadratic_form_bounds.F.theta_specialization (theta_series_lie_algebra.co M)) {T | ∃ μ, shift_le_x ρ T μ ∧ F μ = 0}
def main_rank_bound : Prop := minimal_model_quantifier fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲, ∀ f ∈ 𝒟.theta_specialization, ∃ F ∈ tempered_analytic_functions D μ₀, ∀ T μ, shift_le_x ρ T μ → F μ = f T
def definable_set_for_groups : Prop := minimal_model_quantifier fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', shift_le_x ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T), shift_le_x ρ T' μ')) ∧
  ∀ S', schneider_transcendence_height D μ₀ Γ S' ↔ ∃ 𝔥 T, theta_series_lie_algebra.good_sequence_properties 𝔥 T ∧ theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T), shift_le_x ρ T' μ}

end automorphic_transfer_framework.analytic_matrix_symplectic
