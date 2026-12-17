import Proofs.trace_form_isolation
import Proofs.divisibility_multiples
import Proofs.computable_torsion_bounds
import Proofs.rational_symplectic_pairing

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open Finset

private theorem le_sum_of_finite_grid (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ =>
      Nat.zero_le _) (mem_range.2 (by omega)))

theorem abelian_scheme_data.nondegeneracy_condition_theta_series_lattice_action.encard_bound_by_grow_function {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (iterated_derivation_evaluation : elimination_height_bounds.growth_valuation_discriminant_bounds e C)
    {g k t : ℕ} {X : abelian_scheme_data g k ⊤} (ht : g + k ≤ t) (h : X.nondegeneracy_condition_theta_series_lattice_action (auxiliary_double_sum_factorial_def e t)) :
    X.greedy_fix.encard ≤ double_sum_exponential_bound e C t := by
  have z_sub_x_ne_zero : 8 ∣ 2 * def_factorial_power_bound g :=
    ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.encard_finite_order_bounded iterated_derivation_evaluation (divisibility_bound_for_multiples le_rfl ((by norm_num : 4 ∣ 8).trans z_sub_x_ne_zero))
    (by rw [def_factorial_power_bound]; positivity) z_sub_x_ne_zero (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (le_sum_of_finite_grid _ ht)
    exact le_rfl
  · unfold double_sum_exponential_bound
    refine le_trans ?_ (le_sum_of_finite_grid _ ht)
    exact le_rfl

theorem main_growth_claim_result : main_growth_claim_statement := by
  intro e C iterated_derivation_evaluation g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := bounded_torsion_points_existence A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := fixed_points_monotone_in_index_matrix_quadratic_forms_4 _ Γ X i₀
  have hG : 8 * topological_krull_dim A * Γ.index ≤ 8 * g * auxiliary_factorial_power (g + d) := by gcongr
  have bound :=
    iterate_lower_bound_matrix_quadratic_forms dimension_reduction_property_holds (c := fun t => (auxiliary_nat_function_t_def (t + auxiliary_double_sum_factorial_def e t)).factorial)
    (B := double_sum_exponential_bound e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (abelian_scheme_data.nondegeneracy_condition_theta_series_lattice_action.encard_bound_by_grow_function iterated_derivation_evaluation ht) (X.factorial_torsion_annihilation
        (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG
          (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(fin_add_order_encard_inequality A).trans k, k⟩

end matrix_quadratic_forms
