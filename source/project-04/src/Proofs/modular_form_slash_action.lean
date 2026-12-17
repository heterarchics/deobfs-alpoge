module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def slash_weight_k (k : ℕ) (f : ℍ → ℂ) : ℍ × ℂ → ℂ := fun x => x.2 ^ k * f x.1

noncomputable def slash_action (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) : ℍ × ℂ → ℂ :=
  fun x => F (γ • x.1, x.2 / (((γ 1 0 : ℤ) : ℂ) * (x.1 : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

noncomputable def generators_with_eisenstein {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : ι ⊕ Fin 2 → ℍ × ℂ → ℂ :=
  Sum.elim (fun i => slash_weight_k (k i) (g i)) ![slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆]

noncomputable def adjoin_generators_subalgebra {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : Subalgebra ℂ (ℍ × ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (generators_with_eisenstein k g))

noncomputable def generator_in_subalgebra_modular_forms_eisenstein_galois {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) : adjoin_generators_subalgebra k g :=
  ⟨generators_with_eisenstein k g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def coset_smul_trivial : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (B : Type) [CommRing B] [Algebra ℂ B] [MulSemiringAction G B]
    [SMulCommClass G ℂ B] (φ ψ : B →ₐ[ℂ] ℂ), H.FiniteIndex → (∀ h ∈ H, ∀ b : B, h • b = b) →
    (∀ b : B, (∀ g : G, g • b = b) → φ b = ψ b) → ∃ g : G, ∀ b, φ (g • b) = ψ b

def modular_form_e4_e6 : Prop :=
  ∀ (w : ℕ) (f : ModularForm 𝒮ℒ w), ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
    ∀ τ, f τ = MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P

def slash_operator_modular : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    ∀ F ∈ adjoin_generators_subalgebra k (fun i => g i), ∀ γ : SL(2, ℤ),
      slash_action γ F ∈ adjoin_generators_subalgebra k (fun i => g i) ∧ (γ ∈ Gamma N → slash_action γ F = F)

def aeval_weighted_homogeneous_decomposition : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ adjoin_generators_subalgebra k (fun i => g i), (∀ γ : SL(2, ℤ), slash_action γ F = F) →
      ∃ (W : ℕ) (f : ∀ w : ℕ, ModularForm 𝒮ℒ w), ∀ x : ℍ × ℂ,
        F x = ∑ w ∈ Finset.range (W + 1), x.2 ^ w * f w x.1

def invariant_in_adjoin_E4_E6 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ adjoin_generators_subalgebra k (fun i => g i), (∀ γ : SL(2, ℤ), slash_action γ F = F) →
      F ∈ Algebra.adjoin ℂ {slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆}

def modular_form_weight_scaling : Prop := modular_form_e4_e6 → aeval_weighted_homogeneous_decomposition → invariant_in_adjoin_E4_E6

def weakly_holomorphic_q_expansion : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ P : MvPolynomial (ι ⊕ Fin 2) ℂ, MvPolynomial.aeval (generators_with_eisenstein k fun i => g i) P = 0 →
      MvPolynomial.aeval (generators_with_eisenstein k fun i => g i)
        (MvPolynomial.rename (Sum.map u id) (P.map (σ : ℂ →+* ℂ))) = 0

def galois_extension_exists : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι) (τ : ℍ) (μ : ℂ), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∃ ψ : adjoin_generators_subalgebra k (fun i => g i) →ₐ[ℂ] ℂ,
      (∀ i, ψ (generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) (.inl (u i))) = σ (μ ^ k i * g i τ)) ∧
      ψ (generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) (.inr 0)) = σ (μ ^ 4 * ModularForm.E₄ τ) ∧
      ψ (generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) (.inr 1)) = σ (μ ^ 6 * ModularForm.E₆ τ)

def permuted_evaluation_vanishing : Prop := weakly_holomorphic_q_expansion → galois_extension_exists

def mobius_slash_action : Prop := coset_smul_trivial → slash_operator_modular → invariant_in_adjoin_E4_E6 → galois_extension_exists → galois_equiv_modular_forms

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
