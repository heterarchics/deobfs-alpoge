import Proofs.fiber_polynomial_roots

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2

def structure_with_polynomial_data.good_behavior_condition {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : structure_with_polynomial_data X n) (y : X → integral_data k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.power_series_interpolation_condition σ →
  (∃ N e u, integral_data.full_reduction_structure_axioms (y ∘ σ) N e u ∧ ¬integral_data.separation_condition_fiber_polynomial_separation u ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (e / N) ∧
    (e = 0 → (u 0).sub_equiv_mapped_inductive → log_growth_condition_height_bound_conjectures_3 σ θ 0)) ∧
  (log_growth_condition_height_bound_conjectures_3 σ θ 0 → ∃ N u, integral_data.full_reduction_structure_axioms (y ∘ σ) N 0 u ∧ ¬integral_data.separation_condition_fiber_polynomial_separation u ∧ (u 0).sub_equiv_mapped_inductive)

def main_good_behavior_statement : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n)
  (y : X → integral_data k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).good_function_structure_probabilistic_independence_bounds) →
    U.good_behavior_condition y ψ θ → ∃ A : dynamical_system_data X, A.meromorphic_order_bound U ψ ∧ A.trivial_order_condition U θ

end bounded_height_framework.height_bound_conjectures_2
