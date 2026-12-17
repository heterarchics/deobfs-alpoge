import Proofs.bounded_system_height
import Proofs.auxiliary_height_bound

noncomputable section

namespace multivariate_polynomial_homogeneous.height_bound_main.dual_extension_main_theorem

open _root_.diophantine_approximation_height_bounds NumberField MvPolynomial Module

def auxiliary_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : algebraic_system σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (ρ i)) → S.system_height_bounded g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v →
        S.system_solution_condition c (x ∘ .inl) →
        height_bound_condition_height_bound_main_2 g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (x ∘ .inl) ∨
            ∃ (S' : algebraic_system σ) (c' : S'.γ → F), S'.system_height_bounded (G g) ∧
            S'.system_solution_condition c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def level_induction_hypothesis : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → bounded_height_framework.V.algebraic_independence_bounding.inductive_descent_property G → main_height_bound_property_height_bound_main_2 G → auxiliary_growth_condition G'

def final_step_hypothesis : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → auxiliary_growth_condition G → direct_height_bound_property G'

theorem main_theorem_auxiliary_growth_condition_group (f_is_additive : bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_algebraic_independence_bounding) (level : level_induction_hypothesis)
    (final : final_step_hypothesis) :
    step2_preserves_direct_height_bound :=
  fun G _ h next step => final _ _ ((f_is_additive G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end multivariate_polynomial_homogeneous.height_bound_main.dual_extension_main_theorem
