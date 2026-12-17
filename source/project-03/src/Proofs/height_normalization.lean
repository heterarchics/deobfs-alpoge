module
public import Proofs.normalized_log_height_2

public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private theorem normalized_height_equals_log_height_over_degree {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    degree_weight_finsupp x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [degree_weight_finsupp, height_product_height_and_lattice_definitions, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem element_height_ratio {K : Type} [Field K] [NumberField K] (a : K) :
    log_height_single_element a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have kernel_nonzero : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [log_height_single_element, height_with_unity_prepended, h1, normalized_height_equals_log_height_over_degree _ kernel_nonzero, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem height_normalization_conjecture_theorem : height_normalization_conjecture :=
  ⟨fun _ _ _ a => element_height_ratio a, fun _ _ _ _ x hx => normalized_height_equals_log_height_over_degree x hx⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
