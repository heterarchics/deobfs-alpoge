module
public import Proofs.cone_frobenius_lifting
public import Proofs.cone_witt_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial descent_data_frobenius_lifting

namespace Cone

variable (𝒞 : Cone)

def cone_bounded_degree_monic_family (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def cone_weighted_homogeneous_root_separable (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.action_2 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).Separable ∧
      ∀ ω : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : graded_ring_data (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝒜 : extended_polynomial_valuation_conditions 𝒮),
          Nonempty (𝒞.cone_structure_gaussian_theta_transformations_2 (𝒞.root_ideal_span root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.action_2 p = (p * e + b : ℕ)

structure cone_evaluation_cross_scale_structure {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) w
  iterate_monotone_exponent : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.cone_good_point y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.cone_good_point y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.action_2 l * y l) (P f) = ev k _ y (P f)

end Cone

namespace equal_sums_powers_main

def max_p1_b_plus_c (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def max_p1_b_plus_s_squared (p₁ b s : ℕ) : ℕ := max_p1_b_plus_c p₁ b (s * s)

def bound_prop_with_constant_c (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.cone_weighted_homogeneous_root_separable g e b p₁ →
    𝒞.cone_bounded_degree_monic_family c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.cone_witt_vector_condition g e b' fun _ => p₀ p₁ b' c

def bound_prop_with_parameter_s (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.cone_weighted_homogeneous_root_separable g e b p₁ →
    𝒞.bounded_size_condition s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.cone_witt_vector_condition g e b' fun _ => p₀ p₁ b' s

def bound_prop_composition (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.cone_witt_vector_condition g e b p₁ →
    𝒞.cone_bounded_degree_monic_family c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.cone_witt_vector_condition g e b' fun d => p₀ (p₁ d) b' c

end equal_sums_powers_main

end bounded_height_framework.gaussian_theta_transformations
