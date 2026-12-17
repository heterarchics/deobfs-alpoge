module

public import Proofs.witt_vector_teichmuller_4
public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3)

theorem teichmuller_approximation_in_p_adic_completion : witt_vector_teichmuller_approximation := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
