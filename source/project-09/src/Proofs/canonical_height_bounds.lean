import Proofs.number_field_p_adic
import Proofs.house_function_bounds
import Proofs.minkowski_ideal_existence
import Proofs.house_place_bounds
import Proofs.height_log_norm_identity

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F diophantine_approximation_height_bounds

theorem height_bound_by_max_number_field_p_adic_transfer {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ log_house x := by
  have h := height_log_norm_identity_main F x 1 one_ne_zero
  have h_deformation : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : log_abs_norm_algebraic_height_and_house_bound (1 : 𝓞 F) = 0 := by simp [log_abs_norm_algebraic_height_and_house_bound]
  rw [h_deformation, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * log_house x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold log_house
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (place_le_house_algebraic_height_and_house_bound w _))
  rw [← Finset.sum_mul, sum_multiplicities_eq_degree_algebraic_height_and_house_bound] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * log_house x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem valuation_of_algebraic_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = log_abs_norm_algebraic_height_and_house_bound x := by
  unfold negation_vector log_abs_norm_algebraic_height_and_house_bound
  rw [max_eq_right (house_function_and_height_multiplicativity.norm_ge_one_for_nonzero_integer x hx)]

theorem height_function_axioms_number_field_p_adic_transfer_3 : height_function_axioms_number_field_p_adic_transfer_2 := by
  intro F _ _
  refine ⟨house_lower_bound_one, fun x y => ?_⟩
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hneg, hnn, log_height_division_bound, hnorm, -, hint⟩ := integral_element_height_axioms_hold F x y
  refine ⟨hmul, bound_add_diophantine_approximation_bounds_7, hneg, hnn, log_height_division_bound, height_bound_by_max_number_field_p_adic_transfer x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * log_house (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [negation_vector] using this
    · rw [valuation_of_algebraic_norm x hx]
      exact (hnorm hx).2
  · intro hx
    rw [valuation_of_algebraic_norm x hx, sum_log_places_equals_height x hx]
  · intro L hL
    refine ⟨fun h w => ?_, house_log_bound_algebraic_height_and_house_bound hL⟩
    have h1 : w (x : F) ≤ Real.exp (log_house x) := by
      unfold log_house
      rw [Real.exp_log (by positivity)]
      exact (place_le_house_algebraic_height_and_house_bound w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem minkowski_lattice_existence_main : minkowski_lattice_existence_number_field_p_adic_transfer := minkowski_existence_holds

end bounded_height_framework.V.number_field_p_adic_transfer
