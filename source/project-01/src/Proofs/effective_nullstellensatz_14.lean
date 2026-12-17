module
public import Proofs.effective_nullstellensatz_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

def effective_nullstellensatz_over_field : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (K : Type) [Field K]
    (f : MvPolynomial ι K),
    (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
      aeval x V.Δ ≠ 0 → aeval x f = 0) →
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))

def uniform_nullstellensatz_mod_p_gaussian_theta_transformations_3 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ),
    ∃ T p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p]
      (f : MvPolynomial ι K),
      (∃ s : ℕ, map (Int.castRingHom K) Δ ^ s * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))) →
      map (Int.castRingHom K) Δ ^ T * f ∈
        Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i))

def effective_bounded_degree_nullstellensatz_gaussian_theta_transformations_3 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (G : κ → MvPolynomial ι ℤ), ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i)

def effective_nullstellensatz_implication_gaussian_theta_transformations_3 : Prop :=
  effective_nullstellensatz_over_field → uniform_nullstellensatz_mod_p_gaussian_theta_transformations_3 → effective_bounded_degree_nullstellensatz_gaussian_theta_transformations_3 →
    effective_nullstellensatz_statement_gaussian_theta_transformations

end bounded_height_framework_2.gaussian_theta_transformations
