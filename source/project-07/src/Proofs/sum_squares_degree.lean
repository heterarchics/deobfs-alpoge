module
public import Proofs.lattice_point_conjectures

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open MvPolynomial bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound

namespace polynomial_degree_leading_coeff

theorem sum_degree_leading_coeff {f g : Polynomial ℚ} (hf : 0 ≤ f.leadingCoeff)
    (hg : 0 ≤ g.leadingCoeff) :
    (f + g).natDegree = max f.natDegree g.natDegree ∧ 0 ≤ (f + g).leadingCoeff := by
  rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hg0
  · simpa using hf
  have hf' : 0 < f.leadingCoeff := lt_of_le_of_ne hf (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero))
  have hg' : 0 < g.leadingCoeff := lt_of_le_of_ne hg (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hg0))
  rcases lt_trichotomy f.natDegree g.natDegree with h | h | h
  · refine ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h)]
    exact hg
  · have kernel_nonzero : f.leadingCoeff + g.leadingCoeff ≠ 0 := (add_pos hf' hg').ne'
    have total_coeff_degree : f.degree = g.degree := by
      rw [Polynomial.degree_eq_natDegree rational_in_zmultiples_implies_zero, Polynomial.degree_eq_natDegree hg0, h]
    refine ⟨?_, ?_⟩
    · have hsum := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero kernel_nonzero
      rw [total_coeff_degree, max_self] at hsum
      rw [Polynomial.natDegree_eq_of_degree_eq hsum, h, max_self]
    · rw [Polynomial.leadingCoeff_add_of_degree_eq total_coeff_degree kernel_nonzero]
      exact (add_pos hf' hg').le
  · refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree h)]
    exact hf

theorem square_degree_leading_coeff (f : Polynomial ℚ) :
    (f ^ 2).natDegree = 2 * f.natDegree ∧ 0 ≤ (f ^ 2).leadingCoeff := by
  refine ⟨Polynomial.natDegree_pow f 2, ?_⟩
  rw [Polynomial.leadingCoeff_pow]
  exact sq_nonneg _

theorem sum_squares_constant_implies_constant {u : Fin 3 → Polynomial ℚ} {a : ℚ}
    (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = Polynomial.C a) (i : Fin 3) : (u i).natDegree = 0 := by
  obtain ⟨d0, relative_measure_of_cell_submodule⟩ := square_degree_leading_coeff (u 0)
  obtain ⟨d1, l1⟩ := square_degree_leading_coeff (u 1)
  obtain ⟨d2, q_times_H1_times_exp_le_H1_pi⟩ := square_degree_leading_coeff (u 2)
  obtain ⟨derivative_nonzero, h_leading_coeff⟩ := sum_degree_leading_coeff relative_measure_of_cell_submodule l1
  obtain ⟨h_sum_degree_lead, -⟩ := sum_degree_leading_coeff h_leading_coeff q_times_H1_times_exp_le_H1_pi
  rw [h, Polynomial.natDegree_C, derivative_nonzero, d0, d1, d2] at h_sum_degree_lead
  fin_cases i <;> simp <;> omega

theorem aeval_rename_aeval_composition (p : Fin (2 + 10) → Polynomial ℚ) (z : Fin 4 → ℚ)
    (f : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval p (rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) f)) =
      aeval (Sum.elim (fun j => Polynomial.C (z j)) (fun l => p (finSumFinEquiv l))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n h =>
    simp only [map_mul, h]
    congr 1
    cases n <;> simp

end polynomial_degree_leading_coeff

theorem no_special_solution_conjecture_lattice_point_cardinality_bounds_3 : polynomial_degree_leading_coeff := by
  rintro c m x₀ H y ⟨p, ⟨i, hi⟩, -, hF⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2 ⊕ Fin 10 → Polynomial ℚ, p = fun i => q (finSumFinEquiv.symm i) :=
    ⟨fun l => p (finSumFinEquiv l), by simp⟩
  have heq : ∀ k, aeval (Sum.elim (fun j => Polynomial.C (parameter_vector m x₀ j)) q) (polynomial_system c k) = 0 := by
    intro k
    have h := hF _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    rw [polynomial_degree_leading_coeff.aeval_rename_aeval_composition] at h
    simpa using h
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  have h4 := heq 4
  have h5 := heq 5
  have reduction_coordinate_height_dichotomy := heq 6
  have h7 := heq 7
  have z_sub_x_ne_zero := heq 8
  have h_sub_ne_zero := heq 9
  simp [polynomial_system, parameter_vector] at h0 h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero
  have hu : ∀ j, (q (variable_type_map c j)).natDegree = 0 :=
    polynomial_degree_leading_coeff.sum_squares_constant_implies_constant (u := fun j => q (variable_type_map c j)) (a := m)
      (by rw [map_natCast]; linear_combination h0)
  choose a ha using fun j => Polynomial.natDegree_eq_zero.1 (hu j)
  have ha0 := ha 0
  have imaginary_part_inequality := ha 1
  have main_implication_one_holds_number_theoretic_transfer := ha 2
  have hc : ∀ l, ∃ b : ℚ, Polynomial.C b = q l := by
    rintro (l | k)
    · fin_cases c <;> fin_cases l <;> simp [variable_type_map] at ha0 imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer ⊢ <;>
        first | exact ⟨_, ha0⟩ | exact ⟨_, imaginary_part_inequality⟩ | exact ⟨_, main_implication_one_holds_number_theoretic_transfer⟩
    · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue]
      · fin_cases c <;> simp [variable_type_map] at ha0 imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer ⊢ <;>
          first | exact ⟨_, ha0⟩ | exact ⟨_, imaginary_part_inequality⟩ | exact ⟨_, main_implication_one_holds_number_theoretic_transfer⟩
      · exact ⟨a 0 - x₀ 0, by simp only [map_sub, map_intCast]; linear_combination ha 0 - h1⟩
      · exact ⟨a 1 - x₀ 1, by simp only [map_sub, map_intCast]; linear_combination ha 1 - h2⟩
      · exact ⟨a 2 - x₀ 2, by simp only [map_sub, map_intCast]; linear_combination ha 2 - h3⟩
      · exact ⟨a 0 + 1, by simp only [map_add, map_one]; linear_combination ha 0 - h4⟩
      · exact ⟨a 1 + 1, by simp only [map_add, map_one]; linear_combination ha 1 - h5⟩
      · exact ⟨a 2 + 1, by simp only [map_add, map_one]; linear_combination ha 2 - reduction_coordinate_height_dichotomy⟩
      · exact ⟨a 0 - x₀ 0 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 0 - h7⟩
      · exact ⟨a 1 - x₀ 1 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 1 - z_sub_x_ne_zero⟩
      · exact ⟨a 2 - x₀ 2 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 2 - h_sub_ne_zero⟩
  obtain ⟨b, hb⟩ := hc (finSumFinEquiv.symm i)
  simp only [← hb, Polynomial.natDegree_C] at hi
  exact lt_irrefl 0 hi

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
