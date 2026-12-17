module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

def solution_uniqueness_field_lifting_and_implicit_function_2 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v → trivial_square_zero_spec ρ x v' → v = v'

def jacobian_nondegeneracy_transfer : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), zero_preserving_map x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def algebraic_independence_descent_field_lifting_and_implicit_function : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : galois_descent_data_galois_descent_heights σ) (X : transcendence_data_diophantine_approximation_framework_2) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), field_extension_data (G g) X (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) c' x' →
  zero_preserving_map (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → has_small_degree_annihilator (G^[10] g) (x ∘ .inl)

def approximation_or_embedding_existence : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → field_nonvanishing_polynomial G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : galois_descent_data_galois_descent_heights σ) (X : transcendence_data_diophantine_approximation_framework_2) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), field_extension_data (G g) X (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) c' x' → bounded_family_operations (G^[30] g) (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), zero_preserving_map (Sum.elim c' x') (Sum.elim c x) →
    has_small_degree_annihilator (G^[60] g) (S.combined_evaluation_algebraic_independence_bounding c (x ∘ .inl)) ∨ ∃ z : valuation_data_diophantine_approximation_framework_2 X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def implicit_function_solution_existence : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → unique_witness_height_bound G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : galois_descent_data_galois_descent_heights σ)
  (X : transcendence_data_diophantine_approximation_framework_2) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
  field_extension_data (G g) X (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, trivial_square_zero_spec ρ x' v' ∧ (∀ s l, bounded_dependence_with_constant (G^[5] g) (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, bounded_dependence_with_constant (G^[5] g) (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) (cauchy_determinant x' v' I)

def solution_compatibility_under_embedding : Prop := solution_uniqueness_field_lifting_and_implicit_function_2 → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : valuation_data_diophantine_approximation_framework_2 K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x' v' → trivial_square_zero_spec ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def char_zero_lifting_with_derivations : Prop := solution_uniqueness_field_lifting_and_implicit_function_2 → field_jacobian_criterion → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  trivial_square_zero_spec ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (shift_deriv : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (x₀ ∘ I ∘ e)) = cauchy_determinant x' v' I

def main_height_bound_field_lifting_and_implicit_function : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → bounded_complexity_framework.entropy_admissibility G → field_wronskian_bound G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : galois_descent_data_galois_descent_heights σ) (X : transcendence_data_diophantine_approximation_framework_2)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (good_subring_structure : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (shift_deriv : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (good_subring_structure i))) → field_extension_data (G g) X (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) c' x' →
    (∀ s l, bounded_dependence_with_constant (G^[5] g) (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, bounded_dependence_with_constant (G^[5] g) (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) (cauchy_determinant x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (x₀ ∘ I ∘ e)) = cauchy_determinant x' v' I) →
    ∃ 𝒢 : Finset X.K, bounded_family_operations (G^[30] g) (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → height_bound_condition_height_bound_generator_system g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          height_bound_exists_diophantine_approximation_framework_2 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def main_theorem_implication_field_lifting_and_implicit_function : Prop := solution_uniqueness_field_lifting_and_implicit_function_2 → jacobian_nondegeneracy_transfer → algebraic_independence_descent_field_lifting_and_implicit_function → approximation_or_embedding_existence → implicit_function_solution_existence → solution_compatibility_under_embedding →
  char_zero_lifting_with_derivations → main_height_bound_field_lifting_and_implicit_function → field_prop_lift_preserves_field_extension_transfer_10

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
