import Proofs.scaled_monomial_transform

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
namespace house_function_and_theta_polynomials
open entropy_decomposition_determinant MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem house_mul_le_mul_house_function_and_theta_polynomials (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg_house_function_and_theta_polynomials (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_sum_subadditivity {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem house_one_le_one_house_function_and_theta_polynomials : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem house_pow_le_pow_house (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_house_function_and_theta_polynomials _))

end House

end house_function_and_theta_polynomials

end bounded_height_framework
