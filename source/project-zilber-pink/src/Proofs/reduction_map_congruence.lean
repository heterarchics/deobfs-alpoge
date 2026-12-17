module
public import Proofs.matroid_field_bridge
public import Proofs.reduction_map_monotonicity
public import Proofs.submodule_reduction

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
open entropy_decomposition_determinant normed_smul_metric_space
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem preserves_congruence {z : M.F} {R' : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R') : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (Z.field_map z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [red_step_commutes, red_step_commutes, h1 a]
  · rw [red_step_commutes, h2]
    exact red_top_is_top_scaled_section_coefficient_bounds_3 Z
  · rw [red_step_commutes, h3]
    exact red_bot_is_bot_scaled_section_coefficient_bounds_3 Z

theorem red_commutes_with_transform (z : M.F) (R' : ℕ) : matrix_step_filtration_foundations.reverse_window_sequence (Z.field_map z) R' = Z.red (matrix_step_filtration_foundations.reverse_window_sequence z R') := by
  unfold matrix_step_filtration_foundations.reverse_window_sequence
  rw [red_commutes_with_supr]
  simp only [red_step_commutes]

end additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
