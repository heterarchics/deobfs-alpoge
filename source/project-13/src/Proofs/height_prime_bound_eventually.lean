module

public import Proofs.height_prime_bounds
import Proofs.sl3_generators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : adelic_structure} (d : entropy_structure A)

theorem eventually_satisfies_height_and_prime_bounds : ∀ᶠ C in atTop, d.descent_inequality C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.eventually_main_property_holds.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, indicator_nnreal_module_map_teichmuller, hC₂⟩ := (d.eventually_property_height_and_prime_bounds_2.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, nd_coeff_result, h_entropy_bound_3⟩ := d.determinant_main_bound
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add frobenius_composition hR₀ hR₁
    fin range prodLift_x off
  have h : eisenstein_lattice_construction.four_distinct_indices a b c E R₀ R₁ ν := ⟨ha, hab, add, frobenius_composition, hR₀, hR₁, fin, range, prodLift_x, off⟩
  have total_rank_sum := h.total_rank_sum
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have dense_subring_structure_construction := h_entropy_bound_3 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at dense_subring_structure_construction
  have above := h.gen_set_at_j d star
  have below := h.interval_index_set d dense_subring_structure_construction
  have sections := indicator_nnreal_module_map_teichmuller h.main_comparison ν (2 * E.total_rank_sum) (by rw [h.rank_three_degree_equals_three_R0]; omega)
  simp only [eisenstein_lattice_construction.four_distinct_indices.main_comparison, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degree_plus_weighted_log ν (h.main_comparison.atom_collection (2 * E.total_rank_sum)) at sections
  have m₁ := eisenstein_lattice_construction.bound_log_quadratic (m := 2 * E.total_rank_sum + 2 * R₁) (n := E.total_rank_sum) (by omega) (by nlinarith)
  have m₂ := eisenstein_lattice_construction.bound_log_quadratic (m := 4 * R₀ + 3) (n := E.total_rank_sum) (by omega) (by nlinarith)
  have m₃ := eisenstein_lattice_construction.bound_log_quadratic (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.total_rank_sum + 2 * R₁)) (n := E.total_rank_sum) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.total_rank_sum := by exact_mod_cast (by omega : R₀ ≤ E.total_rank_sum)
  have n₁ : (R₁ : ℝ) ≤ E.total_rank_sum := by exact_mod_cast (by omega : R₁ ≤ E.total_rank_sum)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.total_rank_sum : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have box_set : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * entropy_bound_m (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := nonneg_something (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left box_set hC₁
  have e₆ := mul_le_mul_of_nonneg_left box_set hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end entropy_structure
end entropy_decomposition_determinant
