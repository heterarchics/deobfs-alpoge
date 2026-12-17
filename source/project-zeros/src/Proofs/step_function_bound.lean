module
public import Proofs.sign_function_integral
public import Proofs.modular_lattice_metric_2
public import Proofs.step_function_integral_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.height_step_function
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space
open Set

theorem step_function_val_difference_bound {𝔏 : Type} [valued_complete_lattice 𝔏] (u : step_function_structure_entropy_decomposition_determinant 𝔏) {lo hi : ℝ} (h_bound_70 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule B) u - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule A) u ∧
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule B) u - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.translate_step (-lo)).step 0 = ⊤ := by rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; simpa using hlo
  have h_approx_cond_14 : ∀ a, hi - lo < a → (u.translate_step (-lo)).step a = ⊥ := fun a ha => by
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := additive_combinatorics_sieve.Field.step_function_integral_bounds (u.translate_step (-lo)) le_rfl (by linarith) hs0 h_approx_cond_14 hAB
  rw [step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end additive_combinatorics_sieve.Field.height_step_function
