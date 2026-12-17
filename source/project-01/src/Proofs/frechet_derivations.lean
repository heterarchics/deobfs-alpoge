import Proofs.valuation_wronskian_bound_2
import Proofs.valuation_algebraic_independence
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open IntermediateField Set

theorem shift_deriv (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (galois_fixed_matrix_entries : derivation_approximation_framework.valuation_ring_special_element_existence) : derivation_approximation_framework.analytic_divisor_factorization := by
  intro k K _ _ _ _ fg σ _ _ O u i δ adjugate_times_eval un scalar_mul_filtration_step
  obtain ⟨θ, χ, top, cylinder_indicator⟩ := (galois_fixed_matrix_entries k K fg σ O u i adjugate_times_eval).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ cylinder_indicator (by
    rintro _ ⟨a, rfl⟩ o
    exact composition_bound adjugate_times_eval.2.1 adjugate_times_eval.2.2 un.1 δ (fun c => scalar_mul_filtration_step _ (Or.inl ⟨c, rfl⟩) (coefficients_in_ring_of_integers adjugate_times_eval.2.2 c))
      (fun j => scalar_mul_filtration_step _ (Or.inr ⟨j, rfl⟩) (u_in_ring_of_integers adjugate_times_eval.2.1 adjugate_times_eval.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
