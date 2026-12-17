import Proofs.bounded_height_lift
import Proofs.lifted_growth_finiteness
import Proofs.lead_degree_growth_bounds
import Proofs.frame_height_lift_bound
import Proofs.height_bound_conjectures_lattice
import Proofs.weighted_homogeneous_euler

set_option autoImplicit false

namespace iterated_growth_bounds
open NumberField Module bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (sub_fin_succ)

theorem iterated_bound_monotone {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem iterate_99_preserves_property {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : good_function_structure_probabilistic_independence_bounds G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (iterated_bound_monotone h b)⟩

theorem dominated_function_has_property {E G : ℕ → ℕ} (h : number_field_height.polynomial_height_and_nat_abs_sum E) (le : ∀ g, E g ≤ G g) : uniform_filtration_lift_structure.ratio_bound_statement G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 reduction_coordinate_height_dichotomy =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 reduction_coordinate_height_dichotomy).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((compute_bound_expression_properties F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem triple_iterate_has_property {E G : ℕ → ℕ} (h : number_field_height.polynomial_height_and_nat_abs_sum E) (hG : good_function_structure_probabilistic_independence_bounds G) (le : ∀ g, E g ≤ G g) :
    uniform_filtration_lift_structure.determinant_height_bound_statement ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  uniform_filtration_lift_structure.implication_chain_step_6_parametrized_height_bounds_3 compute_bound_expression_properties _ _ ⟨iterate_99_preserves_property (iterate_99_preserves_property hG), fun _ => le_rfl⟩
    (uniform_filtration_lift_structure.implication_chain_step_five compute_bound_expression_properties height_bound_system.vanishing_on_nonbranch_image _ _ ⟨iterate_99_preserves_property hG, fun _ => le_rfl⟩
      (dominated_function_has_property h fun g => (le g).trans (iterated_bound_monotone hG g)) (combined_six_hypotheses_bundle.lift_implication_chain_step_three _ _ ⟨hG, fun _ => le_rfl⟩)
      (combined_six_hypotheses_bundle.implication_chain_step_four _ _ ⟨hG, fun _ => le_rfl⟩))

def lift_to_extended_index (g : ℕ) : ℕ := sub_fin_succ 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((lift_to_extended_index^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem tower_f2_monotone (k : ℕ) {a b : ℕ} (h : a ≤ b) : sub_fin_succ k a ≤ sub_fin_succ k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem iterated_function_satisfies_opaque_property : good_function_structure_probabilistic_independence_bounds lift_to_extended_index :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (tower_f2_monotone 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem size_satisfies_determinant_height_bound : uniform_filtration_lift_structure.determinant_height_bound_statement size :=
  triple_iterate_has_property (number_field_height.conjecture_A_instance degree_function_properties_hold _ number_field_height.is_height_bound_conjectures_and_lattice_reduction_2) iterated_function_satisfies_opaque_property fun _ => Nat.le_add_right _ _

theorem malle_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * height_error_bound B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [height_error_bound, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem product_property_preserved {G : ℕ → ℕ} (h : uniform_filtration_lift_structure.determinant_height_bound_statement G) : elimination_height_bounds.determinant_height_bound_statement G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 => (h n σ ν B β ρ h1 h2 F x v ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (malle_bound _ F))

theorem size_product_property : elimination_height_bounds.determinant_height_bound_statement size fun n d => size n * d ^ (size n + 1) := product_property_preserved size_satisfies_determinant_height_bound

end iterated_growth_bounds
