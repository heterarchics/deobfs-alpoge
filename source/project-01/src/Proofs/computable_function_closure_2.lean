module
public import Proofs.weierstrass_sequence_bounds


@[expose] public section

namespace valuation_height_bounds_3

private theorem computable_linear_function_valuation_height_bounds_5_2 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem computable_composition_valuation_height_bounds_5 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem computable_binary_function_preserves_computability_valuation_height_bounds_5_3 : computable_binary_function_preserves_computability_valuation_height_bounds_5_2 := by
  intro A hA
  have hs : Computable linear_formula_36m40 := (computable_linear_function_valuation_height_bounds_5_2 36 40).of_eq fun _ => rfl
  have hf : Computable linear_formula_3m7 := (computable_linear_function_valuation_height_bounds_5_2 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (helper_A_seven_times_plus_twelve A) := by
    have := computable_composition_valuation_height_bounds_5 hA (computable_linear_function_valuation_height_bounds_5_2 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [helper_A_seven_times_plus_twelve]
    ring
  have h2 : Computable₂ (helper_C_seven_times_plus_seventy_two A) :=
    computable_composition_valuation_height_bounds_5 hA (computable_linear_function_valuation_height_bounds_5_2 7 72) hs
  have h3 : Computable₂ (helper_A_two_times_plus_twelve A) := by
    have := computable_composition_valuation_height_bounds_5 hA (computable_linear_function_valuation_height_bounds_5_2 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [helper_A_two_times_plus_twelve]
    ring
  have h4 : Computable₂ (helper_C_two_times_plus_fifteen A) :=
    computable_composition_valuation_height_bounds_5 hA (computable_linear_function_valuation_height_bounds_5_2 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((computable_linear_function_valuation_height_bounds_5_2 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, helper_A_base_case, helper_A_seven_times_plus_twelve, linear_formula_36m40]; ring

end valuation_height_bounds_3
