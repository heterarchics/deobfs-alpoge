import Proofs.laurent_pole_approximation
import Proofs.discriminant_local_sections

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
open submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {B : Type} {k d : ℕ}

def lift_to_extended_index (ξ : lifting_data_valuation_ring_axioms 2) : lifting_data_valuation_ring_axioms 1 := fun _ => ξ 0

def discriminant_root_set (U : structure_with_polynomial_data B 1) (u : B → integral_data k d) (Δ : MvPolynomial (Fin 2) ℂ) : structure_with_polynomial_data (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def discriminant_separability_condition (U : structure_with_polynomial_data B 1) (u : B → integral_data k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : lifting_data_valuation_ring_axioms 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (lift_to_extended_index ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.fiber_of_p (lift_to_extended_index ξ), ((u x).F (ξ 1)).Separable

theorem projection_first_component (v : lifting_data_valuation_ring_axioms 1) (t : ℂ) : lift_to_extended_index ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem projection_analytic (ξ : lifting_data_valuation_ring_axioms 2) : AnalyticAt ℂ lift_to_extended_index ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem projection_continuous_analytic_root_trivialization : Continuous lift_to_extended_index := continuous_pi fun _ => continuous_apply 0

theorem eval_rename_projection (ξ : lifting_data_valuation_ring_axioms 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (lift_to_extended_index ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem projection_degree_bound (ξ : lifting_data_valuation_ring_axioms 2) : squared_norm_sum_main_multivariable_approximation (lift_to_extended_index ξ) ≤ squared_norm_sum_main_multivariable_approximation ξ := by
  rw [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_one]
  exact component_sq_le_sum_sq_norms ξ 0

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
