module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

private lemma cast_complex_sum_eq_real_sum {g : ℕ} (M k : ℕ) (c : derivation_rank_kernel_structure g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_of_is_one {g : ℕ} (M k : ℕ) (c : derivation_rank_kernel_structure g M) :
    ‖twisting_factor M k c‖ = 1 := by
  rw [twisting_factor, cast_complex_sum_eq_real_sum]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma coefficient_extract_one {g M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M) :
    cone_element_scalar_mult hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [cone_element_scalar_mult, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma coefficient_extract_one_is_one {g M : ℕ} (c : derivation_rank_kernel_structure g M) : twisting_factor M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [twisting_factor, h]

theorem instance_gaussian_theta_transformations_6 : norm_and_identity_conditions :=
  fun _ _ hM k => ⟨norm_of_is_one _ k, coefficient_extract_one hM, coefficient_extract_one_is_one⟩

end bounded_height_framework_2.gaussian_theta_transformations
