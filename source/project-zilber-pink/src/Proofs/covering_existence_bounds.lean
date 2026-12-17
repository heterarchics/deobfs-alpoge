import Proofs.bounded_degree_vanishing

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.Y
open matrix_quadratic_form_bounds MvPolynomial
variable {g : ℕ} (Γ : Subgroup (multiplicative_submultiplicative g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (triplet_structure g))

def def_maximal_existence : Prop := ∃ 𝒬 : Finset (Set (triplet_structure g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, schneider_transcendence_height Γ Q ∧ Q ⊆ V ∧ sparse_generator_exists K M (dim (eval_family_on_support Γ) Q) ω Q ∧ lattice_invariant_set Γ ω' Q) ∧
    ∀ S, schneider_transcendence_height Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def dimension_decrease_covering : Prop := is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) V → ∀ S, IsLeast {S | schneider_transcendence_height Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (separating_model_data g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ complex_structure_matrix K k P ∧ (∃ τ ∈ V, eval (rational_theta_series M τ) P ≠ 0) ∧
    ∀ T, schneider_transcendence_height Γ T → T ⊆ S → dim (eval_family_on_support Γ) V + dim (eval_family_on_support Γ) T < dim (eval_family_on_support Γ) S → ∀ τ ∈ V ∩ T, eval (rational_theta_series M τ) P = 0

def finite_exceptional_set_property : Prop := is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) V → dim (eval_family_on_support Γ) V = 1 → ∀ S, IsLeast {S | schneider_transcendence_height Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (triplet_structure g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, schneider_transcendence_height Γ T → T ⊆ S → dim (eval_family_on_support Γ) T + 2 ≤ dim (eval_family_on_support Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = multiplicative_action_instance γ.1 τ₀) ∧ bounded_field_degree K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | schneider_transcendence_height Γ T₀ ∧ τ ∈ T₀} T₀ ∧ lattice_invariant_set Γ ω' T₀

def subalgebra_extension_existence (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (eval_family_on_support Γ) V →
    ∀ δ D e K, 0 < e → graded_finite_generation D K → bounded_degree_cut K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      def_maximal_existence Γ K M ω ω' V ∧ dimension_decrease_covering Γ K M ω V ∧ finite_exceptional_set_property Γ K M ω ω' V

def uniform_bounded_degree : Prop := ∀ g, chain_threshold_structure fun M => ∃ C κ, subalgebra_extension_existence g M C κ
def reduction_axioms : Prop := ∀ g M, 0 < M → tag_of g ∣ M → subalgebra_extension_existence g M (saturation_set g M) (entropy_bound_function M)

def galois_automorphisms_alg_closure : Prop := ∀ g M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ symm_implies g, bounded_field_degree ⊥ M d τ →
    ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ τ ∈ S} S ∧ lattice_invariant_set Γ ((entropy_bound_function M * d : ℝ) ^ entropy_bound_function M) S

end approximation_growth_bounds.Y
