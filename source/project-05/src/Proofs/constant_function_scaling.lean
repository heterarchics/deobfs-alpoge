module
public import Proofs.rational_approx_witt_vector

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.constant_function_weight_scaling
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

theorem weight_constant_function (p : ℕ) {ι : Type} {dep : ι → ℕ} (t : ℝ) (c : grid_index_type dep) :
    dual_vector_sum_formula p (fun _ => t) c = t * dual_vector_sum_formula p 1 c := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.constant_function_weight_scaling

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring in
theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.theorem_holds : bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.height_bound_with_linear_map := by
  intro p _ K _ _ n α β _ _ den num T k θ a P hT hP
  classical
  have hgen : ∀ (τ : α ⊕ β → ℝ) (B : ℝ), T (P ^ (a + θ)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ B → (∀ l, 0 ≤ τ l) →
      span_of_weighted_images p K n T θ a P ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ B := by
    intro τ B hB hτ
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, -, rfl⟩
    have h := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hB
    exact mem_closed_sublevel_iff.2 fun c hc => le_trans (mem_closed_sublevel_iff.1 h c hc) (by linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) hτ I])
  refine ⟨fun k' hk' => ?_, fun τ t₀ γ ht₀ hτ hγ symplectic_period_result => ?_⟩
  · refine hgen 1 k' ?_ (fun _ => by simp)
    have h1 := hT.deg 1 1 _ _ zero_le_one (fun _ => ⟨by simp, by simp⟩) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP (a + θ))
    refine mem_closed_sublevel_iff.2 fun c hc => le_trans (mem_closed_sublevel_iff.1 h1 c hc) ?_
    have hk : ((linear_theta_k_formula n k θ a : ℕ) : ℝ) ≤ k' := by exact_mod_cast hk'
    simp only [linear_theta_k_formula] at hk
    push_cast at hk ⊢
    linarith
  · have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
    have h_degree_bound_10 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * k) := mem_closed_sublevel_iff.2 fun c hc => by
      have e1 := weighted_sum_monotone_in_weights (p := p) (ω' := fun _ => t₀) (fun l => (hτ l).2) c
      rw [constant_function_weight_scaling.weight_constant_function] at e1
      have e2 := mem_closed_sublevel_iff.1 hP c hc
      linarith [mul_le_mul_of_nonneg_left e2 ht₀]
    have house_pow_le_pow_house : P ^ (a + θ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * γ + θ * (t₀ * k)) := by
      rw [pow_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 symplectic_period_result a) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_degree_bound_10 θ)
    have h1 := hT.deg τ t₀ _ _ ht₀ hτ house_pow_le_pow_house
    refine hgen τ _ (mem_closed_sublevel_iff.2 fun c hc => le_trans (mem_closed_sublevel_iff.1 h1 c hc) (le_of_eq ?_)) g_nonzero_tau
    push_cast
    ring
