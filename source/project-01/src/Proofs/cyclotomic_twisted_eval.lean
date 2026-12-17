module
public import Proofs.gaussian_theta_galois_equivariance
public import Proofs.jacobian_vanishing_ideal
public import Proofs.symplectic_reduction_properties
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

def cyclotomic_subfield (M : ℕ) : Subfield ℂ :=
  Subfield.closure {root_of_unity_gaussian_theta_transformations M 1}

def permuted_aeval_hom (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ →ₐ[ℂ]
      MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def twisted_evaluation_map_gaussian_theta_transformations_2 (φ : ℂ ≃+* ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (fun c => φ (theta_series_zero_linear_term M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ.symm c)) / ε (σ.symm c))

def coefficients_in_cyclotomic_subfield (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ vanishing_ideal_gaussian_theta_transformations_2 g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ |
      Q ∈ vanishing_ideal_gaussian_theta_transformations_2 g M ∧ ∀ m, Q.coeff m ∈ cyclotomic_subfield M}

def invariance_under_permuted_automorphism (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ,
      (∀ m, P.coeff m ∈ cyclotomic_subfield M) →
      (P ∈ vanishing_ideal_gaussian_theta_transformations_2 g M ↔
        permuted_aeval_hom σ (twisting_factor M k) (P.map (φ : ℂ →+* ℂ)) ∈ vanishing_ideal_gaussian_theta_transformations_2 g M)

def closure_under_ring_maps_and_twists_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ cyclotomic_subfield M → ψ x ∈ cyclotomic_subfield M) ∧
      ∀ (k : ℕ) (c : derivation_rank_kernel_structure g M), twisting_factor M k c ∈ cyclotomic_subfield M

def vanishing_of_twisted_eval (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ vanishing_ideal_gaussian_theta_transformations_2 g M, eval (twisted_evaluation_map_gaussian_theta_transformations_2 φ σ (twisting_factor M k) τ z) P = 0

def main_implication_vanishing_gaussian_theta_transformations_3 : Prop :=
  closure_under_ring_maps_and_twists_gaussian_theta_transformations_3 → ∀ (g M : ℕ) (hM : 0 < M), coefficients_in_cyclotomic_subfield g M →
    invariance_under_permuted_automorphism g M hM → vanishing_of_twisted_eval g M hM

def finset_preservation_under_sigma : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T → good_finset_gaussian_theta_transformations M (T.map σ.toEmbedding)

def existence_of_zprime_for_related_matrices : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ₁ → symmetric_positive_definite_complex_matrix τ₂ → theta_proportional_gaussian_theta_transformations_2 M τ₁ τ₂ →
      ∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 M τ₁ τ₂ z z'

def proportional_twist_relation (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), symmetric_positive_definite_complex_matrix τ' ∧
        (fun c => twisting_factor M k c * theta_series_zero_linear_term M τ' (σ c)) = κ • (φ ∘ theta_series_zero_linear_term M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)) =
            r • fun c => twisting_factor M k c * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z' (σ c)

def main_implication_proportional_twist_gaussian_theta_transformations_2 : Prop :=
  zero_locus_membership_prop → nonvanishing_on_divisible_level → finset_preservation_under_sigma → theta_nonvanishing_gaussian_theta_transformations_4 →
    existence_of_zprime_for_related_matrices → norm_and_identity_conditions →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      vanishing_of_twisted_eval g M hM → proportional_twist_relation g M hM

def scaling_invariance_of_vanishing_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), 1 ≤ g → 0 < M → symmetric_positive_definite_complex_matrix τ →
    ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      (∀ z, eval (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P = 0

def algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def base_case_g_zero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), twisted_period_equivalence 0 M hM

def main_implication_g_positive_gaussian_theta_transformations_2 : Prop :=
  scaling_invariance_of_vanishing_gaussian_theta_transformations_2 → prime_ideal_condition → transcendence_degree_exact → prime_ideal_equality_from_independence_gaussian_theta_transformations_2 →
    algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_2 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      proportional_twist_relation g M hM → twisted_period_equivalence g M hM

def uniform_bound_for_main_property : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → twisted_period_equivalence g M hM

end bounded_height_framework_2.gaussian_theta_transformations
