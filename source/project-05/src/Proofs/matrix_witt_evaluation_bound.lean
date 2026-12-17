module
public import Proofs.height_data_rules

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def matrix_witt_vector_evaluation (m N : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    tree_truncation_data p (Fin N) (computable_with_exp_bound K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : Fin N => m + 1) (galois_orbit_finiteness_2 i j) * teichm_ller_lift p (fun _ : Fin N => m + 1) K j

def monomial_witt_polynomial (m N : ℕ) (e : Fin N → ℕ) : tree_truncation_data p (Fin N) (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) :=
  fun i => teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K i.succ

def support_restriction_submodule (m N : ℕ) (s : ℝ) : Submodule K (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def main_existence_statement_height_and_lattice_definitions_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (galois_orbit_finiteness_2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) * N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : computable_with_exp_bound K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ weight_eq_submodule p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N (galois_orbit_finiteness_2 f)) P₀ ∈
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K (indicator_function_graded_ideal_witt_constructions {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N (galois_orbit_finiteness_2 f)) P₀) ∈
          support_restriction_submodule p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def derivative_support_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : computable_with_exp_bound K fun _ : Fin N => m + 1) (σ : ℝ), galois_orbit_finiteness_2.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) P) ∈
      support_restriction_submodule p K m N σ →
    ∀ I : grid_index_type fun _ : Fin N => m + 1, dual_vector_sum_formula p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e)
          (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) (D p K I P)) ∈
        support_restriction_submodule p K m N (σ - (m + 1) * (r₁ + 1) * c)

def evaluation_vanishing_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (P : computable_with_exp_bound K fun _ : Fin N => m + 1) (δ c : ℝ), galois_orbit_finiteness_2.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K (indicator_function_graded_ideal_witt_constructions {j}) δ) →
    ∀ I : grid_index_type fun _ : Fin N => m + 1, dual_vector_sum_formula p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) (D p K I P) ∈
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K (indicator_function_graded_ideal_witt_constructions {j}) (δ - c)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
