import Proofs.transcendence_conditions
import Proofs.dvr_derivation_uniformizer
set_option autoImplicit false

namespace transcendence_main_conjectures.dvr_derivation_integrality
open Set

theorem valuation_integrality_from_three_hypotheses (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.analytic_divisor_factorization) : transcendence_main_conjectures.valuation_integrality_from_jacobian := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i unit_valuation_one_implies_isometry tb mem v1 transcendence_basis_index_has_ordering hu
  obtain ⟨D, weighted_derivative_combination, -⟩ := (main_result_6_2 k K fg σ _ tb).1
  obtain ⟨⟨adjugate_times_eval, fiber_over_set⟩, -, -, injective_update, -⟩ := valuation_extension_property_instance k K fg σ O u i transcendence_basis_index_has_ordering
  obtain ⟨π, un, fac⟩ := teichm_ller_lift O
  have d' := injective_update π un
  obtain ⟨E, lift_to_zmod_p_pow, -⟩ := (main_result_6_2 k K fg σ _ d'.1).1
  have scalar_mul_filtration_step : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine shift_deriv k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have weighted_finsupp_sum_def : E i π = 1 := by simpa using lift_to_zmod_p_pow.dual i i
  have mu_prime_at_base : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using lift_to_zmod_p_pow.dual i j
  have prime_ideal_covering_property : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact fiber_over_set c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, weighted_derivative_combination, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := stab_u (D a) unit_valuation_one_implies_isometry.1 (by
    rintro _ ⟨b, rfl⟩
    have := weighted_derivative_combination.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) unit_valuation_one_implies_isometry.2
  have coeff_map_sum : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => prime_ideal_covering_property _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := scalar_mul_filtration_step _ (index_type_constructor un.1 un.2.1 fac prime_ideal_covering_property (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, scalar_mul_filtration_step _ (weighted_finsupp_sum_def ▸ one_mem O) (fun j n => mu_prime_at_base j n ▸ zero_mem O) y my, scalar_mul_filtration_step (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [weighted_finsupp_sum_def, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [mu_prime_at_base j n, mul_zero, sub_zero]
      exact coeff_map_sum j n) y my⟩) coeff_map_sum x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end transcendence_main_conjectures.dvr_derivation_integrality
