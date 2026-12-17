module
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework

def product_formula_vanishing (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ negation_vector (Algebra.norm ℤ (z (u j))) ≤ k * J ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (negation_vector (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → negation_vector M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, map_stab p _ _ (X (u j, i))) ^ g j) s,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def uniform_bound_existence_height_and_lattice_definitions (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → number_field_smoothness d ι κ n s k (B k) (B k)

def k_squared_reduction_height_and_lattice_definitions_2 : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    number_field_smoothness d ι κ n s (5 * k ^ 2) J₀ Q → product_formula_vanishing d ι κ n s k J₀ Q

def composed_bound (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (k : ℕ) : ℕ := (B (combined_degree_bound_bounded_height_framework k) + 1) * (combined_degree_bound_bounded_height_framework k + 1)

def composed_uniform_bound_height_and_lattice_definitions_3 : Prop :=
  ∀ B combined_degree_bound_bounded_height_framework : ℕ → ℕ, finite_type_bound_property B → oracle_property combined_degree_bound_bounded_height_framework → uniform_bound_existence_height_and_lattice_definitions (composed_bound B combined_degree_bound_bounded_height_framework)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
