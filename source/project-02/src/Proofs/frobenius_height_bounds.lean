import Proofs.degree_submodule_bound
import Proofs.matrix_ring_homomorphism
import Proofs.truncated_binomial_matrix

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace degree_map_lower_bound

variable {F : Type} [Field F] [NumberField F]

theorem unit_mul_neg_unit_eq_one_frobenius_height_bounds {R : Type} [CommRing R] (s : R) : upper_triangular_unipotent_matrix_degree_bound_main_assembly s * upper_triangular_unipotent_matrix_degree_bound_main_assembly (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulVec_injective_frobenius_height_bounds {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e).mulVec := by
  have h : matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-s)) e * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e = 1 := by
    rw [← charpoly_mul_reversal, unit_mul_neg_unit_eq_one_frobenius_height_bounds, charpoly_one_x]
  intro v w hvw
  have := congrArg (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem house_bound_power_frobenius_height_bounds (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_coefficient_bound_frobenius_height_bounds (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    log_house (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e k i) ≤ e * (Real.log 2 + log_house s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_p_divides : matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    eisenstein_lattice_construction.binomial_matrix_entry_formula s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have house_pow_le_pow_house : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_p_divides]
    refine (house_bound_power_frobenius_height_bounds s _ _ _).trans ?_
    exact mul_le_mul hch house_pow_le_pow_house (pow_nonneg (house_nonneg _) _) (by positivity)
  have nonvanishing_log_representation := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at nonvanishing_log_representation
  unfold log_house
  rw [← hm]
  linarith

end degree_map_lower_bound

theorem main_struct_instance_degree_bound_main_assembly : degree_map_lower_bound := by
  intro A s e S hS
  have h := A.dg.h_injective_mul_vec (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e) S (e * (Real.log 2 + log_house s)) hS
    (degree_map_lower_bound.mulVec_injective_frobenius_height_bounds s e) (degree_map_lower_bound.log_coefficient_bound_frobenius_height_bounds s e)
  rwa [Fintype.card_fin] at h

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
