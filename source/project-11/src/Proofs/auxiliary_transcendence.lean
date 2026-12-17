import Proofs.nullstellensatz_height_lift
import Proofs.fast_growing_hierarchy

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework MvPolynomial bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition
open Fintype (card)

def eval_map_with_constants {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def evaluation_map_with_auxiliary {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def linear_independence_substitution : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, main_estimates_and_descent g (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e)
      (fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, main_estimates_and_descent (G g) P ∧ height_bound_framework_3.recursive_height_bound_chain.subst
        c P ≠ 0 ∧
      aeval (eval_map_with_constants x (x ∘ e)) (height_bound_framework_3.recursive_height_bound_chain.subst c P) = 0

def auxiliary_divisor_statement : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (eval_map_with_constants x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (evaluation_map_with_auxiliary μ x t) V = 0 ∧
    aeval (evaluation_map_with_auxiliary μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (evaluation_map_with_auxiliary μ x t) (pderiv (.inr none) V) =
        -aeval (evaluation_map_with_auxiliary μ x t) (pderiv (.inl l) V)

def irreducible_factor_evaluation : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
    MvPolynomial (Option (Fin s)) F, V ∣ W ∧ (∃ α, V.coeff α = 1) ∧
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def inductive_step_property_auxiliary_vanishing_and_main_results : Prop := ∀ a G, dominates_tower a G → polynomial_annihilator_existence a G → linear_independence_substitution a G^[2]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
