import Proofs.fiber_polynomial_roots

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system

abbrev resolution_configuration_properties (k d n : ℕ) : Type := integral_data k d × (Fin n → ℂ × ℂ)

namespace resolution_configuration_properties
variable {k d n : ℕ} (u : resolution_configuration_properties k d n)

def loc_scale (κ : ℂ) (u : resolution_configuration_properties k d n) : resolution_configuration_properties k d n :=
  (integral_data.loc_scale κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def sub_equiv_mapped_inductive : Prop := u.1.sub_equiv_mapped_inductive ∧ Function.Injective u.2

def good_function_structure_probabilistic_independence_bounds : Prop := u.1.good_function_structure_probabilistic_independence_bounds ∧ (∀ i, u.2 i ∈ u.1.def_X univ) ∧ Function.Injective fun i => (u.2 i).1

def not_algebraically_independent_wrt_bound : Prop := u.1.sub_equiv_mapped_inductive → ∀ i, (u.1.F (u.2 i).1).Separable

def separation_condition_fiber_polynomial_separation (u : ℂ → resolution_configuration_properties k d n) : Prop := integral_data.separation_condition_fiber_polynomial_separation (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.is_normalized_x ((u 0).2 i).1

def full_reduction_structure_axioms (y : ℂ → resolution_configuration_properties k d n) (N : ℕ) (e : ℤ) (u : ℂ → resolution_configuration_properties k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).not_algebraically_independent_wrt_bound ∧ ¬separation_condition_fiber_polynomial_separation u ∧ ∃ H : ℂ × ℂ → resolution_configuration_properties k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).sub_equiv_mapped_inductive) ∧ {l | ¬(H (s, l)).good_function_structure_probabilistic_independence_bounds}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = loc_scale (s ^ e) (u s) ∧ (u s).good_function_structure_probabilistic_independence_bounds

end resolution_configuration_properties

def admits_local_resolution {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : structure_with_polynomial_data X m) (y : X → resolution_configuration_properties k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.power_series_interpolation_condition σ →
  (∃ N e u, resolution_configuration_properties.full_reduction_structure_axioms (y ∘ σ) N e u ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (e / N) ∧ (e = 0 → (u 0).sub_equiv_mapped_inductive → log_growth_condition_height_bound_conjectures_3 σ θ 0)) ∧
  (log_growth_condition_height_bound_conjectures_3 σ θ 0 → ∃ N u, resolution_configuration_properties.full_reduction_structure_axioms (y ∘ σ) N 0 u ∧ (u 0).sub_equiv_mapped_inductive)

def main_resolution_theorem_statement : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X m)
  (y : X → resolution_configuration_properties k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).good_function_structure_probabilistic_independence_bounds) → admits_local_resolution U y ψ θ → ∃ A : dynamical_system_data X, A.meromorphic_order_bound U ψ ∧ A.trivial_order_condition U θ

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
