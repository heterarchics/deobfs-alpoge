import Proofs.sl2_frame_composition
import Proofs.quadratic_form_density_iteration
import Proofs.quadratic_form_divisibility
import Proofs.torsion_lattice_bound
import Proofs.subgroup_torsion_annihilation
import Proofs.idempotent_dimension_reduction

namespace matrix_quadratic_forms_2

open Finset

open private encard_iterate_lower_bound fin_add_order_torsor_encard_le from Proofs.quadratic_form_density_iteration

private theorem entry_le_double_sum (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem shimura_data_matrix_quadratic_forms.vanishing_on_fixed_points.encard_bound_by_function {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (gauss_norm : elimination_height_bounds.determinant_height_bound_statement e C)
    {g k t : ℕ} {X : shimura_data_matrix_quadratic_forms g k ⊤} (ht : g + k ≤ t) (h : X.vanishing_on_fixed_points (auxiliary_double_sum_factorial_def e t)) :
    X.greedy_fix.encard ≤ auxiliary_double_sum_power_def e C t := by
  have z_sub_x_ne_zero : 8 ∣ 2 * def_factorial_power_bound g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.injection_card_bound gauss_norm (divisibility_bound_matrix_quadratic_forms le_rfl ((by norm_num : 4 ∣ 8).trans z_sub_x_ne_zero))
    (by rw [def_factorial_power_bound]; positivity) z_sub_x_ne_zero (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (entry_le_double_sum _ ht)
    exact le_rfl
  · unfold auxiliary_double_sum_power_def
    refine le_trans ?_ (entry_le_double_sum _ ht)
    exact le_rfl

theorem main_growth_claim_instance : main_growth_claim_statement := by
  intro e C gauss_norm g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := torsion_bound_via_lattice A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := fixed_points_monotone_in_index_matrix_quadratic_forms_2 _ Γ X i₀
  have hG : 8 * galois_stabilizer_spec.dim A * Γ.index ≤ 8 * g * auxiliary_factorial_power (g + d) := by gcongr
  have bound := encard_iterate_lower_bound dimension_reduction_via_projection_public (c := fun t => (auxiliary_nat_function_t_def (t + auxiliary_double_sum_factorial_def e t)).factorial)
    (B := auxiliary_double_sum_power_def e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (shimura_data_matrix_quadratic_forms.vanishing_on_fixed_points.encard_bound_by_function gauss_norm ht) (X.subgroup_torsion_annihilation (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(fin_add_order_torsor_encard_le A).trans k, k⟩

end matrix_quadratic_forms_2
