module

public import Proofs.galois_field_instances
public import Proofs.step_function_evaluation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve

theorem grid_function_type.S_bounded_by_one {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.iterative_join h η j μ ≤ 1 := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem main_existence_with_polynomial_bound : ∃ vec_to_int : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    integral_section_main vec_to_int sc g T' → (g.β * T') ^ vec_to_int ≤ sc.G → sc.τ ≤ (T' ^ vec_to_int)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → grid_function_type) (k₁ : ℤ), (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ vec_to_int ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.field_sieve_data sc q ((P α).iterative_join g.β g.η)) := by
  obtain ⟨c, hc⟩ := additive_combinatorics_sieve.existence_of_bound_c_for galois_field_instance_available
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy σ P k₁ hP hk q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one => ?_⟩
  have left_kernel_of_one_minus_eps : ∀ α, Nonempty (w.field_sieve_data sc q ((P α).iterative_join g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy _ q (grid_function_type.S_is (hP α) _ _)
      (grid_function_type.evaluation_bound_under_condition (hP α) g le_rfl hk) (grid_function_type.S_bounded_by_one (hP α) _ _) integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
  exact ⟨fun α => (left_kernel_of_one_minus_eps α).some⟩

end spectral_character_approximation
