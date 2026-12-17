import Proofs.minkowski_approximation

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField

theorem norm_nonneg_number_field_main_result {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ mean_log_abs_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem rule_output_bounded_by_J {F : Type} [Field F] [NumberField F] {T : problem_data} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (left_kernel_of_one_minus_eps : 0 < J) (hV : admissible_data_algebraic_number_theory_minkowski T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, mean_log_abs_norm (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have h_index_to_var := (hV.index_to_variable r hr f hf).2
  have h_third_component_8 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left left_kernel_of_one_minus_eps.le (by linarith)
  have h0 := norm_nonneg_number_field_main_result (y r.z f.ϖ)
  exact ⟨div_nonneg h0 left_kernel_of_one_minus_eps.le, (div_le_one left_kernel_of_one_minus_eps).2 (by linarith)⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
