import Proofs.height_bound_nonnegativity
import Proofs.height_house_sum_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module Height Polynomial bounded_height_framework.D

variable {F : Type} [Field F] [NumberField F]

theorem height_triangle_inequality_algebraic_number_theory_minkowski (x y : F) : diophantine_approximation_height_bounds.ht (x + y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have level_weight : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_add_le x y
  rw [level_weight] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [div_le_iff₀ hd]
  have e : (logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F + Real.log 2) * finrank ℚ F =
      logHeight₁ x + logHeight₁ y + finrank ℚ F * Real.log 2 := by
    field_simp
  rw [e]
  linarith

theorem height_natural_number_bound_algebraic_number_theory_minkowski (n : ℕ) : diophantine_approximation_height_bounds.ht (n : F) ≤ Real.log (1 + n) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have level_weight : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have e : (n : F) = ∑ _k ∈ Finset.range n, (1 : F) := by simp
  have h := logHeight₁_sum_le (Finset.range n) (fun _ => (1 : F))
  simp only [logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range, level_weight] at h
  have nonvanishing_log_representation : Real.log n ≤ Real.log (1 + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  unfold diophantine_approximation_height_bounds.ht
  rw [e, div_le_iff₀ hd]
  nlinarith

theorem height_add_natural_bound (u : F) (n : ℕ) :
    diophantine_approximation_height_bounds.ht (u + n) ≤ diophantine_approximation_height_bounds.ht u + Real.log 2 + Real.log (1 + n) := by
  linarith [height_triangle_inequality_algebraic_number_theory_minkowski u (n : F), height_natural_number_bound_algebraic_number_theory_minkowski (F := F) n]

theorem height_sub_natural_bound (u : F) (n : ℕ) :
    diophantine_approximation_height_bounds.ht (u - n) ≤ diophantine_approximation_height_bounds.ht u + Real.log 2 + Real.log (1 + n) := by
  have h1 := (bounded_height_framework.F.height_basic_properties_hold F (u - n)).2.2.2.2
  have h2 := height_add_natural_bound (-u) n
  have h3 := (bounded_height_framework.F.height_basic_properties_hold F u).2.2.2.2
  rw [show -(u - n) = -u + n by ring] at h1
  linarith

theorem log_j_upper_bound {d D j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d + D) :
    Real.log (1 + j) ≤ 1 + Real.log d + D := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ d + D := by exact_mod_cast hj
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (1 : ℝ) + j ≤ (2 * d) * (1 + D) := by nlinarith
  have h2 : Real.log (1 + j) ≤ Real.log 2 + Real.log d + Real.log (1 + D) := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : Real.log (1 + D) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + D by linarith)
    linarith
  linarith

theorem rank_log_lower_bound : 1 + Real.log (finrank ℚ F) ≤ height_bound_constant_def F := by
  have h0 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
  have h1 := house_degree_nonneg F
  unfold height_bound_constant_def
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski
