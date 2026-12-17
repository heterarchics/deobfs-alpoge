import Proofs.separation_variable_elimination

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.all_axioms_implication
open malle_conjecture_number_field_counting _root_.diophantine_approximation_height_bounds

theorem tower_step_monotone (h x : ℕ) : sub_fin_succ h x + 1 ≤ sub_fin_succ h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ sub_fin_succ h x + 1 ≤ 2 ^ sub_fin_succ h (x + 1)
    have h₁ : 1 ≤ 2 ^ sub_fin_succ h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (sub_fin_succ h x + 1) ≤ 2 ^ sub_fin_succ h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem tower_function_monotone_in_second_arg {h x y : ℕ} (hxy : x ≤ y) : sub_fin_succ h x ≤ sub_fin_succ h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem tower_lower_bound_tower_factorial_exp_bounds (h x : ℕ) : x ≤ sub_fin_succ h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem tower_square_bound_tower_function_dominance (h x : ℕ) : sub_fin_succ (h + 2) x ^ 2 ≤ sub_fin_succ (h + 2) (x + 1) := by
  show (2 ^ sub_fin_succ (h + 1) x) ^ 2 ≤ 2 ^ sub_fin_succ (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ sub_fin_succ h x * 2 ≤ 2 ^ sub_fin_succ h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (tower_step_monotone h x)

theorem tower_composition_bound (g : ℕ) : cubed_degree_constant (fun g => sub_fin_succ 6 (7 * (g + 4) ^ 4)) g ≤
    sub_fin_succ 6 ((g + 2) ^ 27) := by
  show sub_fin_succ 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ sub_fin_succ 6 ((g + 2) ^ 27)
  refine tower_function_monotone_in_second_arg ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem iterated_tower_bound_tower_function_dominance (g : ℕ) :
    polynomial_degree_constant (cubed_degree_constant fun g => sub_fin_succ 6 (7 * (g + 4) ^ 4)) g ≤ sub_fin_succ 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * sub_fin_succ 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ sub_fin_succ 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ sub_fin_succ 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ sub_fin_succ 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (tower_lower_bound_tower_factorial_exp_bounds 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * sub_fin_succ 6 x ≤ sub_fin_succ 6 x * sub_fin_succ 6 x := Nat.mul_le_mul_right _ hp
    _ = sub_fin_succ (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ sub_fin_succ (4 + 2) (x + 1) := tower_square_bound_tower_function_dominance 4 x
    _ ≤ sub_fin_succ 6 ((g + 2) ^ 27) := tower_function_monotone_in_second_arg hx

theorem tower_dominance_transfer {G G' : ℕ → ℕ} (hf : ∀ g, cubed_degree_constant G g ≤ G' g)
    (ht : ∀ g, polynomial_degree_constant (cubed_degree_constant G) g ≤ G' g) (core : bounded_discriminant_counting G) :
        minimal_poly_height_bounds.good_function_properties G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := minimal_poly_height_bounds.bounded_model_framework.core_implies_properties core
  exact ⟨fun g d hd m hm => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h₁ g d hd m hm) subset_rfl
    (minimal_poly_height_bounds.mul_rpow_le_of_le (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h₂ g d hd D hD) subset_rfl (minimal_poly_height_bounds.mul_rpow_le_of_le (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h₃ g d hd X hX) subset_rfl
        (minimal_poly_height_bounds.mul_rpow_le_of_le (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h₄ g d a hd ha X hX) subset_rfl
            (minimal_poly_height_bounds.mul_rpow_le_of_le (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (minimal_poly_height_bounds.mul_rpow_le_of_le (ht g) (abs_nonneg _) _)⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.all_axioms_implication

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds

theorem main_theorem : all_axioms_implication :=
  all_axioms_implication.tower_dominance_transfer all_axioms_implication.tower_composition_bound
      all_axioms_implication.iterated_tower_bound_tower_function_dominance

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
