import Proofs.power_bound_geometric_decay
import Proofs.monotone_bounded_height

namespace bounded_height_framework.weighted_degree_support

def bound_r_m_N (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def bound_d_n_M (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def bound_s_m_l (s m l : ℕ) : ℕ := bound_r_m_N 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def bound_l (l : ℕ) : ℕ := bound_s_m_l (E.witt_approximation_core.combined_param + 2) (E.witt_approximation_core.four_power_bound_at_base l) l

end bounded_height_framework.weighted_degree_support

open MvPolynomial
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def unique_polynomial_property (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], bound_d_n_M d n M < p →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : computable_with_exp_bound K (const_fin_fun d n)), 0 < θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ bound_d_n_M d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0

def generalized_unique_polynomial (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : computable_with_exp_bound K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval z (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) θ'

def homogeneous_factor_existence (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : computable_with_exp_bound K (const_fin_fun r (m + 1))) (γ : ℝ), 1 ≤ N → bound_r_m_N r m N < p → Q ≠ 0 →
      Q ∈ weight_eq_submodule p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ bound_r_m_N r m N ∧
      map_stab p _ K h ∈ ideal_from_degree_bound p (2 * (r * m) + 1 + r) Q

def resultant_weight_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], homogeneous_factor_existence p K

def polynomial_nonvanishing_property_witt_approximation_core (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ expressible_by_small_circuit p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def real_quadratic_bound : Prop := ∀ s m l : ℕ, 0 < s → polynomial_nonvanishing_property_witt_approximation_core s m l →
    height_bound_monomial_system.existence_property_height_bound_monomial_system (s + 1) l m (bound_s_m_l s m l)

end bounded_height_framework.weighted_degree_support
