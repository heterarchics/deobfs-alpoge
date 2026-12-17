module
public import Proofs.hilbert_nullstellensatz_extension
public import Proofs.growth_hierarchy_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

def alg_indep_generators {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def weighted_eval_map_auxiliary_vanishing_and_main_results {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def existence_of_integer_polynomial : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, main_estimates_and_descent g (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, main_estimates_and_descent (G g) P ∧ subst c P ≠ 0 ∧
      aeval (alg_indep_generators x (x ∘ e)) (subst c P) = 0

def factor_with_nonvanishing_derivative : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (alg_indep_generators x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (weighted_eval_map_auxiliary_vanishing_and_main_results μ x t) V = 0 ∧
    aeval (weighted_eval_map_auxiliary_vanishing_and_main_results μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (weighted_eval_map_auxiliary_vanishing_and_main_results μ x t) (pderiv (.inr none) V) = -aeval (weighted_eval_map_auxiliary_vanishing_and_main_results μ x t) (pderiv (.inl l) V)

def irreducible_factor_evaluation : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V : MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def inductive_step_property_auxiliary_vanishing_and_main_results : Prop := ∀ a G, dominates_tower a G → jacobian_determinant_valuation_bounds a G → existence_of_integer_polynomial a G^[2]

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
