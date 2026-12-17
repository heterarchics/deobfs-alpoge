import Proofs.dynamical_system_quotients

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2

abbrev configuration_type_transcendence_size_parameter_2 (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev integral_data (k d : ℕ) : Type := (configuration_type_transcendence_size_parameter_2 k → ℂ) × (Fin d → ℂ)

def pad_with_N {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace integral_data
variable {k d : ℕ} (u : integral_data k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def loc_scale (κ : ℂ) (u : integral_data k d) : integral_data k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def to_multilinear_map (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def local_component_count (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.to_multilinear_map (ball β r \ {β}))) = n

def is_normalized_x (β : ℂ) : Prop := ∃ n, u.local_component_count β n ∧ (pad_with_N u.2).rootMultiplicity β + n = k

def sub_equiv_mapped_inductive : Prop := ∀ β, u.is_normalized_x β

def good_function_structure_probabilistic_independence_bounds : Prop := u.sub_equiv_mapped_inductive ∧ (pad_with_N u.2).Separable

def matrix_submodule_retraction (u : ℂ → integral_data k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).to_multilinear_map univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).to_multilinear_map (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (pad_with_N (u s).2).eval T * χ (s, T) ^ 2

def separation_condition_fiber_polynomial_separation (u : ℂ → integral_data k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).is_normalized_x β') ∧ (u 0).local_component_count β n ∧
  (pad_with_N (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, matrix_submodule_retraction u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).to_multilinear_map (ball β r \ {β}), ∀ z' ∈ (u 0).to_multilinear_map (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).to_multilinear_map (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def entropy_axioms_full (y : ℂ → integral_data k d) (N : ℕ) (e : ℤ) (u : ℂ → integral_data k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → integral_data k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).sub_equiv_mapped_inductive) ∧
    {l | ¬(H (s, l)).good_function_structure_probabilistic_independence_bounds}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = loc_scale (s ^ e) (u s) ∧ (u s).good_function_structure_probabilistic_independence_bounds

end integral_data

def structure_with_polynomial_data.chart_transition_condition {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : structure_with_polynomial_data X n) (y : X → integral_data k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.modular_equation_condition σ → ∃ N e u, integral_data.entropy_axioms_full (y ∘ σ) N e u ∧ ¬integral_data.separation_condition_fiber_polynomial_separation u ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (e / N) ∧
      (log_growth_condition_height_bound_conjectures_3 σ θ 0 ↔ e = 0 ∧ (u 0).sub_equiv_mapped_inductive)

def fiber_count_bound_height_bound_conjectures_3 : Prop := ∀ (k d : ℕ) (u : integral_data k d) (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.valid_branch_chart → C.chart_parametrization_condition β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.fiber_of_p fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.local_component_count b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def preconnected_existence : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : X → integral_data k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).good_function_structure_probabilistic_independence_bounds) → U.chart_transition_condition y ψ θ →
    ∃ A : dynamical_system_data X, A.meromorphic_order_bound U ψ ∧ A.trivial_order_condition U θ

end bounded_height_framework.height_bound_conjectures_2
