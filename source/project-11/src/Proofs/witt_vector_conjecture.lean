import Proofs.teichmuller_witt_expansion
import Proofs.witt_vector_height_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework
open scoped ENNReal

def base_p_expansion (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def gaussian_sum_partition (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * base_p_expansion p α / (θ * p ^ m))))

def partition_function_bound_conjecture_witt_vector_filtration_2_3 : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → gaussian_sum_partition p m θ 1 ≠ 0 ∧
    gaussian_sum_partition p m θ 1 ≠ ⊤ ∧
  gaussian_sum_partition p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * gaussian_sum_partition p m θ 1

def pigeonhole_digit_sum_conjecture : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
        (base_p_expansion p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S}

def main_witt_vector_conjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (galois_orbit_finiteness_2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
                               16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : computable_with_exp_bound K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ weight_eq_submodule p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_eval p K m N (galois_orbit_finiteness_2 f)) P₀ ∈
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K (indicator_function_graded_ideal_witt_constructions {i}) ((m + 1) * (1 - 1 / X) * θ)

def evaluation_factorization_conjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : witt_vector_family p (Fin N) (computable_with_exp_bound K fun _ : ι => m + 1)) (Q : computable_with_exp_bound K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K (indicator_function_graded_ideal_witt_constructions {k}) c) →
    ∃ Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => teichm_ller_lift p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, map_stab p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.teichmuller_coeff_decomposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * binomial_expansion_teichmuller p r m u).coeff j

def teichmuller_decomposition_implies_evaluation_factorization : Prop := teichmuller_coeff_decomposition → evaluation_factorization_conjecture
def partition_bound_implies_pigeonhole_digit_sum : Prop := partition_function_bound_conjecture_witt_vector_filtration_2_3 → pigeonhole_digit_sum_conjecture
def pigeonhole_digit_sum_implies_main_witt_vector : Prop := pigeonhole_digit_sum_conjecture → main_witt_vector_conjecture

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
