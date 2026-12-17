import Proofs.bounded_degree_vanishing

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.Y
open matrix_quadratic_form_bounds MvPolynomial
variable {g : ℕ} (Γ : Subgroup (multiplicative_submultiplicative g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (valuation_ring_structure g))

def covering_existence_property : Prop := ∃ 𝒬 : Finset (Set (valuation_ring_structure g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, schneider_transcendence_height Γ Q ∧ Q ⊆ V ∧ sparse_generator_exists K M (dim (triple_from_pair Γ) Q) ω Q ∧ lattice_invariant_set Γ ω' Q) ∧
    ∀ S, schneider_transcendence_height Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def multivariate_polynomial_vanishing_bound_covering_existence_bounds : Prop := is_irreducible_component_irreducible_component_dimension_3 (triple_from_pair Γ) V → ∀ S, IsLeast {S | schneider_transcendence_height Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ complex_structure_matrix K k P ∧ (∃ τ ∈ V, eval (rational_theta_series M τ) P ≠ 0) ∧
    ∀ T, schneider_transcendence_height Γ T → T ⊆ S → dim (triple_from_pair Γ) V + dim (triple_from_pair Γ) T < dim (triple_from_pair Γ) S → ∀ τ ∈ V ∩ T, eval (rational_theta_series M τ) P = 0

def finite_set_approximation_one_dim : Prop := is_irreducible_component_irreducible_component_dimension_3 (triple_from_pair Γ) V → dim (triple_from_pair Γ) V = 1 → ∀ S, IsLeast {S | schneider_transcendence_height Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (valuation_ring_structure g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, schneider_transcendence_height Γ T → T ⊆ S → dim (triple_from_pair Γ) T + 2 ≤ dim (triple_from_pair Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = H_det_one γ.1 τ₀) ∧ bounded_degree_ultraproduct_valuation_measure K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | schneider_transcendence_height Γ T₀ ∧ τ ∈ T₀} T₀ ∧ lattice_invariant_set Γ ω' T₀

def subalgebra_extension_existence (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (triple_from_pair Γ) V →
    ∀ δ D e K, 0 < e → graded_finite_generation D K → coeff_bounded_radical_ideal K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      covering_existence_property Γ K M ω ω' V ∧ multivariate_polynomial_vanishing_bound_covering_existence_bounds Γ K M ω V ∧ finite_set_approximation_one_dim Γ K M ω ω' V

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∀ g, chain_threshold_structure fun M => ∃ C κ, subalgebra_extension_existence g M C κ
def reduction_axioms : Prop := ∀ g M, 0 < M → tag_of g ∣ M → subalgebra_extension_existence g M (product_finite_type g M) (sum_lo_sq_times M)

def galois_automorphisms_alg_closure : Prop := ∀ g M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ symm_implies g, bounded_degree_ultraproduct_valuation_measure ⊥ M d τ →
    ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ τ ∈ S} S ∧ lattice_invariant_set Γ ((sum_lo_sq_times M * d : ℝ) ^ sum_lo_sq_times M) S

end approximation_growth_bounds.Y
