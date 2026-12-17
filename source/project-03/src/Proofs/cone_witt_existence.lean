module
public import Proofs.effective_height_bound_2
public import Proofs.cone_witt_polynomial

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace Cone

variable (𝒞 : Cone)

def bounded_size_condition (s : ℕ) : Prop :=
  ∃ (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ)),
    Ideal.span (coeff_invert_map : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I ∧ coeff_invert_map.card ≤ s ∧
    (∀ G ∈ coeff_invert_map, G.totalDegree ≤ s ∧ ∀ a, |G.coeff a| ≤ s) ∧
    (∀ y, (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I ∧
      (q y).natDegree ≤ s ∧
      ∀ k, ((q y).coeff k).totalDegree ≤ s ∧ ∀ a, |((q y).coeff k).coeff a| ≤ s) ∧
    Fintype.card 𝒞.θ ≤ s ∧ Fintype.card 𝒞.η ≤ s ∧ Fintype.card 𝒞.Φ ≤ s ∧ Fintype.card 𝒞.A ≤ s ∧
    (∀ y, 𝒞.wt y ≤ s) ∧ 𝒞.k₁ ≤ s ∧
    (∀ f, (𝒞.W f).totalDegree ≤ s ∧ ∀ a, |(𝒞.W f).coeff a| ≤ s) ∧
    (∀ α, (𝒞.Δ α).totalDegree ≤ s ∧ ∀ a, |(𝒞.Δ α).coeff a| ≤ s) ∧
    (∀ α i, (𝒞.eqn α i).totalDegree ≤ s ∧ ∀ a, |(𝒞.eqn α i).coeff a| ≤ s)

def cone_witt_vector_condition (g e b : ℕ) (p₀ : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
    ∀ x : Fin d → tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ j, 𝒞.cone_good_point (x j)) →
      ∃ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.cone_good_point y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t ^ 𝒞.action_2 l * y l) (P f) =
              ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P f)

theorem cone_witt_implies {g e b : ℕ} {p₀ : ℕ → ℕ} (h : 𝒞.cone_witt_vector_condition g e b p₀) :
    𝒞.affine_section_type g e b := fun d => ⟨p₀ d, fun p _ hp => h d p hp⟩

end Cone

def cone_existence_property_gaussian_theta_transformations_3 (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, 𝒞.is_theta_compatible g M ∧ 𝒞.bounded_size_condition (s g M) ∧
      𝒞.cone_witt_vector_condition g (g * dimension_formula_g g - 2) (b g M) (p₀ g M)

def computable_cone_existence : Prop :=
  ∃ (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ),
    Computable M₀ ∧ Computable₂ s ∧ Computable₂ b ∧
      Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2) ∧ cone_existence_property_gaussian_theta_transformations_3 M₀ s b p₀

theorem cone_property_implies_main {M₀ : ℕ → ℕ} {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ}
    (h : cone_existence_property_gaussian_theta_transformations_3 M₀ s b p₀) : cone_main_hypothesis := by
  intro g hg
  obtain ⟨hpos, h'⟩ := h g hg
  refine ⟨M₀ g, hpos, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, hθ, -, hS⟩ := h' M hM hdvd
  exact ⟨𝒞, b g M, hθ, 𝒞.cone_witt_implies hS⟩


def simplified_cone_property (M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → frame_lift_property g M

theorem simplified_property_implies_main {M₀ : ℕ → ℕ} (h : simplified_cone_property M₀) : uniform_frame_lifting_existence :=
  fun g hg => ⟨M₀ g, (h g hg).1, (h g hg).2⟩

end bounded_height_framework.gaussian_theta_transformations
