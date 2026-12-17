import Proofs.witt_vector_height_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open NumberField bounded_height_framework.height_bound_monomial_system

variable {F : Type} [Field F] [NumberField F]

private theorem house_geometric_mean_positive (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem max_one_mul_le {u v : ℝ} (boolean_component_weight : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) boolean_component_weight (zero_le_one.trans (le_max_left _ _)))

private theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  unfold log_house
  rw [← Real.log_mul (house_geometric_mean_positive _).ne' (house_geometric_mean_positive _).ne']
  refine Real.log_le_log (house_geometric_mean_positive _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (max_one_mul_le (house_nonneg _))

private theorem norm_bounded_by_house_pow_dim (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem norm_le_sup_norm (x : 𝓞 F) : local_height_weight x ≤ log_house x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold local_height_weight negation_vector log_house
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((norm_bounded_by_house_pow_dim x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem height_submultiplicative_main : height_log_max_one_inequalities := fun _ _ _ x y => ⟨height_mul_le_add_height_bounds_and_polynomial_evaluation x y, norm_le_sup_norm x⟩

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
