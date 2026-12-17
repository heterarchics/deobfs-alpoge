module
public import Proofs.auxiliary_data_specialization

@[expose] public section

namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence

theorem integer_approximation_property_witt_coefficient_bounds_3 : integer_approximation_property_witt_coefficient_bounds_2 := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have is_homogeneous_2 : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have bound_monotone_exponent : a / lam < W := (div_lt_iff₀ is_homogeneous_2).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ is_homogeneous_2).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 bound_monotone_exponent
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have h_finrank_sum_eq : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have finrank_dual_sum : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ is_homogeneous_2).1 h1
    linarith
  · have := (div_lt_iff₀ is_homogeneous_2).1 h2
    linarith

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
