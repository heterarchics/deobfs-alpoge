module
public import Proofs.witt_vector_divisibility

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace teichmuller_divisibility_implication

theorem implies_teichmuller_divisibility_implication (h : divisibility_by_power) : teichmuller_divisibility_implication := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => dual_vector_sum_formula p 1 I < 1),
      ∃ R : computable_with_exp_bound K (ring_dim r m), ev K (const_fin_fun 2 (m + 1))
        ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] (D p K I P) = variable_to_witt p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ dual_vector_sum_formula p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (fun _ => zero_le_one) I
    refine h p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * dual_vector_sum_formula p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => dual_vector_sum_formula p 1 I < 1),
    (if hI : I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => dual_vector_sum_formula p 1 I < 1) then R I hI else 0) *
      ev K (const_fin_fun 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [restricted_evaluation_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end teichmuller_divisibility_implication

theorem teichmuller_divisibility_factorization_unconditional : teichmuller_divisibility_implication := teichmuller_divisibility_implication.implies_teichmuller_divisibility_implication trivial_witt_vector_decomposition

end bounded_height_framework.height_bound_framework.polynomial_data_structure
