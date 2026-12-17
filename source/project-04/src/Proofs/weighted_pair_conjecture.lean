import Proofs.valuation_submodule_constructions
import Proofs.transcendence_basis_module_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.weighted_pair_conjecture.C
open Set MvPowerSeries derivation_approximation_framework
theorem weighted_pair_construction (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) : transcendence_main_conjectures.C.box_condition_from_span_valuation_submodule_constructions := by
  intro k K _ _ _ _ fg σ _ _ f D teichmuller_rep_eval N V θ theta_nonvanishing_teichmuller_lift_congruence h
  obtain ⟨⟨τ, ty⟩, e⟩ := binomial_matrix_filtration_bounds_and_binomial_weights.1 k K fg σ f D teichmuller_rep_eval
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ poly_degree_bound_structure τ (U : Set K) := fun i => by
    have := transcendence_basis_module_bounds.coeff_map_membership (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [linear_combination_tau, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ poly_degree_bound_structure τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact transcendence_basis_module_bounds.power_series_power_module (transcendence_basis_module_bounds.single_element_in_module U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact transcendence_basis_module_bounds.power_series_product_module ih (x i)
  have q := transcendence_basis_module_bounds.power_series_power_module (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : linear_combination_tau τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [linear_combination_tau, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, linear_combination_tau τ (fun j => θ * u j) c, transcendence_basis_module_bounds.coeff_map_membership (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end transcendence_main_conjectures.weighted_pair_conjecture.C
