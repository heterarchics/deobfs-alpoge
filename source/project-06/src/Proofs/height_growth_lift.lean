module
public import Proofs.derivation_vanishing_height
public import Proofs.degree_monotone_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open diophantine_approximation_height_bounds NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height

namespace derivation_vanishing_height_bounds

theorem linear_bound_from_coupled_inequalities {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem pair_quantity_nonnegativity (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.height_from_valuations y := by
  unfold Pair.height_from_valuations
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem degree_submodule {G : ℕ → ℕ} (hS : parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : good_index_and_degree_bound g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, main_estimates_and_descent (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y →
        has_small_degree_annihilator (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (pair_bound_monotone (by omega) hf.1) hind
    (fun i => divide_by_nonzero (pair_good_condition_wronskian_nonzero hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem exists_doubling_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := lower_bound_quadratic hG (2 * g)
  have h2 := lower_bound_linear_derivation_vanishing_height_bounds hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem lift_preserves_property_one {G G' : ℕ → ℕ} (hL : Lift G G') (hS : parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G)
    (hV : height_bound_G_variant G) : counting_bound_product_form G' := by
  intro g P T m f h_witness_44 h_extra_hypothesis_2 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := degree_submodule hS h_witness_44 hind
  obtain ⟨g', hg', hgg', h_g_le⟩ := exists_doubling_bound hL.1 g
  have filter_eval_clear_denominator : m ≤ g := by have := h_witness_44.2.1; omega
  obtain ⟨e1, e2, -, -, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := double_iterate_power (d := finrank ℚ F) hL filter_eval_clear_denominator hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (eval_vanishes_monotone e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (monotone_in_g_with_type hgg' h_witness_44) (monotone_in_g_without_type hgg' h_extra_hypothesis_2)
      (fun i => integrality_degree_monotone_polynomial_homogenization_lift h_g_le (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (eval_vanishes_monotone e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := lower_bound_quadratic hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_from_coupled_inequalities (G' g) hA (pair_quantity_nonnegativity P y) hX hY (by exact_mod_cast bounded_height_and_index_main_implication)).trans ?_
  have l_pos := log_discriminant_nonneg_lift_growth_bounds F
  have h_growth_bound_3 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast nonzero_weight_existence_main_implication_chains_2
  have h7 := mul_le_mul_of_nonneg_right h_growth_bound_3 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have z_sub_x_ne_zero : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le l_pos
  nlinarith

theorem lift_preserves_property_two_derivation_vanishing_height_bounds {G G' : ℕ → ℕ} (hL : Lift G G') (hS : parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G)
    (hV : height_bound_mL_over_d_variant G) : counting_bound_ratio_form G' := by
  intro g P T m f h_witness_44 h_extra_hypothesis_2 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := degree_submodule hS h_witness_44 hind
  obtain ⟨g', hg', hgg', h_g_le⟩ := exists_doubling_bound hL.1 g
  have filter_eval_clear_denominator : m ≤ g := by have := h_witness_44.2.1; omega
  obtain ⟨-, -, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := double_iterate_power (d := finrank ℚ F) hL filter_eval_clear_denominator hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (eval_vanishes_monotone (show G (2 * g) ≤ shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) from eval_rename_sum_inr_eq_aeval_map) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (monotone_in_g_with_type hgg' h_witness_44) (monotone_in_g_without_type hgg' h_extra_hypothesis_2)
      (fun i => integrality_degree_monotone_polynomial_homogenization_lift h_g_le (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (eval_vanishes_monotone (show shifted_bound_function_algebraic_independence_bounding G g' (finrank ℚ F) ≤ shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) from bounded_rational_projection_from_linear_map) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := lower_bound_quadratic hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_from_coupled_inequalities (G' g) hA (pair_quantity_nonnegativity P y) hX hY (by exact_mod_cast bounded_height_and_index_main_implication)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (log_discriminant_nonneg_lift_growth_bounds F) (Nat.cast_nonneg _)
  have h_growth_bound : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast bounded_height_and_index_main_implication
  have h_growth_bound_3 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast nonzero_weight_existence_main_implication_chains_2
  have h7 := mul_le_mul_of_nonneg_right h_growth_bound hd
  nlinarith

end derivation_vanishing_height_bounds

open derivation_vanishing_height_bounds

theorem lift_preserves_counting_bounds_height_bound_counting_lift_2 : lift_preserves_counting_bounds_height_bound_counting_lift_3 := fun _ _ hL hS => ⟨lift_preserves_property_one hL hS, lift_preserves_property_two_derivation_vanishing_height_bounds hL hS⟩

end bounded_height_framework.height_bound_counting_lift
