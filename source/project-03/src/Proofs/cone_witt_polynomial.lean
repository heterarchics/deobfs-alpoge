module
public import Proofs.theta_series_shift_2
public import Proofs.bounded_index_witt
public import Proofs.probabilistic_independence_bounds_3

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [h_fintype : Fintype θ]
  [h_instance_2 : Fintype η]
  [h_fintype_8 : Fintype Φ]
  [spec_inclusion_localization : Fintype A]
  [h_total_degree_4 : DecidableEq θ]
  [h_three_le_two_pow : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  cohomology_at_zero : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  is_weighted_homogeneous_2 : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  in_ring : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  weighted_homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  det_divides_delta : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.h_fintype Cone.h_instance_2 Cone.h_fintype_8 Cone.spec_inclusion_localization Cone.h_total_degree_4 Cone.h_three_le_two_pow

namespace Cone

variable (𝒞 : Cone)

def action_2 : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def cone_good_point {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def affine_section_type (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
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

def cone_complex_evaluation {g M : ℕ} (theta_equiv : 𝒞.θ ≃ derivation_rank_kernel_structure g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => theta_series_zero_linear_term M τ (theta_equiv a)) value

def is_theta_compatible (g M : ℕ) : Prop :=
  𝒞.k₁ = dimension_formula_g g ∧
    ∃ (theta_equiv : 𝒞.θ ≃ derivation_rank_kernel_structure g M) (phi_equiv_frame : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.cone_complex_evaluation theta_equiv (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.cone_complex_evaluation theta_equiv (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.cone_complex_evaluation theta_equiv (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.cone_complex_evaluation theta_equiv (fun y => value y τ) τ) (𝒞.W f) = c * extended_frame_determinant M τ (phi_equiv_frame f)

end Cone

def cone_main_hypothesis : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.is_theta_compatible g M ∧ 𝒞.affine_section_type g (g * dimension_formula_g g - 2) b

end bounded_height_framework.gaussian_theta_transformations
