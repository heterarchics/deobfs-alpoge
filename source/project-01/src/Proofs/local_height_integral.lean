import Proofs.local_height_descent_bounds

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant normed_smul_metric_space bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace step_function_sum_identity

theorem b_trivial_submodule_zero (A : masking_structure) (q : Nat.Primes) (n : A.X q) : A.B.prime_eval_at_point q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq_2, (A.prime_subgroup q).lattice_map_bot_is_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem valuation_annihilator_element_zero (A : masking_structure) (q : Nat.Primes) {n : A.X q} (hn : (A.prime_subgroup q).atom_2 n = 0) :
    A.B.prime_eval_at_point q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.limit_of_full_space (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq_2, (A.prime_subgroup q).colon_top_eq_top, top]
  exact mul_eq_zero_of_right _ hn

theorem boundary_sub_unit_zero (A : masking_structure) (q : Nat.Primes) (n : A.X q) : local_height_with_log_weight A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [local_height_with_log_weight, b_trivial_submodule_zero A q n, mul_zero, add_zero]
  exact A.degree_bot_eq_zero_height_and_prime_bounds_2

theorem boundary_top_submodule_zero (A : masking_structure) (q : Nat.Primes) {n : A.X q} (hn : (A.prime_subgroup q).atom_2 n = 0) :
    local_height_with_log_weight A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [local_height_with_log_weight, valuation_annihilator_element_zero A q hn, mul_zero, add_zero]
  exact A.degree_top_eq_zero_height_and_prime_bounds_2

theorem integral_formula_local_height_integral_representation (A : masking_structure) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.prime_subgroup q).atom_2 n = 0)
    (hy : A.finite_step_range_condition y) : A.dual_weighted_def q n y = -∫ a, local_height_with_log_weight A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.prime_eval_at_point q (y.step a) n :=
    (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 hy.1 (fun S => A.B.prime_eval_at_point q S n) (b_trivial_submodule_zero A q n) (valuation_annihilator_element_zero A q hn)).const_mul _
  have h_linear_comb_integral : (A.prime_subgroup q).b y n = ∫ a, A.B.prime_eval_at_point q (y.step a) n := by
    simp only [(A.prime_subgroup q).bilinear_form_integral_representation y hy.1 n hn, structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq_2]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.degree_step_integrable_height_and_prime_bounds_2 hy
  simp only [masking_structure.dual_weighted_def, masking_structure.D, local_height_with_log_weight, h_linear_comb_integral]
  rw [integral_add hd hb, integral_const_mul]
  simp only [masking_structure.degree_2]
  ring

theorem sum_Ioc_eq_range_shift (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end step_function_sum_identity

open step_function_sum_identity in
theorem instance_main_estimates_and_descent_2 : step_function_sum_identity := by
  intro A q n y R hn hy hR
  rw [integral_formula_local_height_integral_representation A q hn hy,
    hR.integral_discretization (local_height_with_log_weight A q n) (boundary_sub_unit_zero A q n) (boundary_top_submodule_zero A q hn),
    sum_Ioc_eq_range_shift R fun a => local_height_with_log_weight A q n (y.step a)]

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
