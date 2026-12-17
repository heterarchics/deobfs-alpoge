import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds

namespace nonarch_sum_and_sign_bounds

theorem nonarchimedean_sum_le_max_nonarch_sum_and_sign_bounds {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (boolean_component_weight : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (boolean_component_weight _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem abs_value_of_perm_sign_is_one {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end nonarch_sum_and_sign_bounds

open nonarch_sum_and_sign_bounds in
theorem nonarchimedean_determinant_bound_instance : nonarch_sum_and_sign_bounds := by
  intro F _ v m M x boolean_component_weight hx hM
  rw [Matrix.det_apply']
  refine nonarchimedean_sum_le_max_nonarch_sum_and_sign_bounds v boolean_component_weight _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, abs_value_of_perm_sign_is_one, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
