import Proofs.eval_submodule_relations

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds


private theorem kappa_strictly_less_than_power_bound {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem bound_formula_expansion_identity (d r s l m κ : ℕ) :
    bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ =
      d * (100 * (r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1))) + 100 * (r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d +
          1))) := by
  rw [bounded_height_framework.height_bound_monomial_system.threshold_k]; ring

private theorem opaque_function_polynomial_upper_bound (r s l m : ℕ) :
    complexity_bound_witt_vector_polynomial_bounds_2 r s l m ≤ 36 * (r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1))) :=
  calc complexity_bound_witt_vector_polynomial_bounds_2 r s l m = 36 * (r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s))) :=
      by rw [complexity_bound_witt_vector_polynomial_bounds_2]; ring
    _ ≤ 36 * (r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem bound_triple_inequality_witt_vector_polynomial_bounds_2 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ ∧ κ < bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ ∧ complexity_bound_witt_vector_polynomial_bounds_2 r s l m ≤
        bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ := by
  have hG := kappa_strictly_less_than_power_bound κ hd
  have norm_inv_two_real_le_one : r ^ 2 ≤ r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := bound_formula_expansion_identity d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1))) + 100 * (r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1)))
        hd
  have hK := opaque_function_polynomial_upper_bound r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem half_bound_inequality (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (complexity_bound_witt_vector_polynomial_bounds_2 r s l m + 2 * degree_formula_value r s l m + (r + 1) * δ) ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : degree_formula_value r s l m ≤ r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1)) :=
    calc degree_formula_value r s l m ≤ bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (r * (l + s + 1)) := by
          rw [degree_formula_value]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1)) := by gcongr
  have delta_eq_pderiv : (r + 1) * δ ≤ 2 * (r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (kappa_strictly_less_than_power_bound κ hd).le)
      _ = 2 * (r ^ 4 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1)) := by ring
  have hK := opaque_function_polynomial_upper_bound r s l m
  rw [bound_formula_expansion_identity, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem linear_bound_inequality_witt_vector_polynomial_bounds_2 (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (complexity_bound_witt_vector_polynomial_bounds_2 r s l m + bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1))) ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m
        κ := by
  have hT : bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1)) ≤ r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := opaque_function_polynomial_upper_bound r s l m
  rw [bound_formula_expansion_identity]
  exact Nat.mul_le_mul_left _ (by omega)

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
