import Proofs.bilinear_form_matrix
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Polynomial in
theorem q_invariant_under_isometry : annihilator_ratio_prop := by
  refine ⟨-7 * I / 192, -1 / 128, fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have phi_preserves_sum_condition := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have bounded_rational_projection_from_linear_map := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at phi_preserves_sum_condition
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at bounded_rational_projection_from_linear_map
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 bounded_rational_projection_from_linear_map
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map
  rw [hq] at e2 phi_preserves_sum_condition
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) phi_preserves_sum_condition
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 bounded_rational_projection_from_linear_map
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : cubic_annihilator a * u = 0 := by rw [cubic_annihilator, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => cubic_annihilator a * z) bounded_rational_projection_from_linear_map
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (cubic_annihilator a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5

end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
