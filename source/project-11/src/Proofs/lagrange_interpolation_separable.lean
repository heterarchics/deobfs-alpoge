import Proofs.dual_number_product_coeff

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
namespace lagrange_interpolation_degree
open Polynomial

theorem degree_bounded_by_d {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (b : Fin d) (c : F) :
    degree (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) < d := by
  have h₁ : (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree ≤ d - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [Finset.card_erase_of_mem]
  have h₂ : d - 1 < d := Nat.sub_lt b.pos one_pos
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h₁.trans_lt h₂)

theorem power_divisibility_sum {F : Type} [Field F] {d : ℕ} (z : Fin d → F) (R : F[X]) :
    (∏ a, (X - C (z a))) ∣
      (∑ b, C (R.eval (z b)) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) - R * derivative
          (∏ a, (X - C (z a))) := by
  classical
  rw [derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := z b) (p := R)
  refine ⟨-k, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  linear_combination (-(∏ a ∈ Finset.univ.erase b, (X - C (z a)))) * hk

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results.lagrange_interpolation_degree

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open Polynomial

theorem rational_separable_interpolation_vandermonde_main_results : vandermonde_main_results.lagrange_interpolation_degree := by
  intro d P v hP
  obtain ⟨a, b, hab⟩ := hP
  let V : ℚ[X] := ∑ i : Fin d, C (v i) * X ^ (i : ℕ)
  refine ⟨-(V * b), ?_⟩
  intro F _ _ z hz
  let adjoin_element_lifting : F[X] := ∑ i : Fin d, C ((v i : F)) * X ^ (i : ℕ)
  have hV : V.map (algebraMap ℚ F) = adjoin_element_lifting := by
    simp [V, adjoin_element_lifting, Polynomial.map_sum]
  have hab' : a.map (algebraMap ℚ F) * P.map (algebraMap ℚ F) + b.map (algebraMap ℚ F) * derivative
      (P.map (algebraMap ℚ F)) = 1 := by
    rw [derivative_map]
    simpa using congrArg (Polynomial.map (algebraMap ℚ F)) hab
  set Q : F[X] := ∏ a, (X - C (z a)) with hQ
  let S : F[X] := ∑ c, C ((-(V * b)).map (algebraMap ℚ F) |>.eval (z c)) * ∏ a ∈ Finset.univ.erase
      c, (X - C (z a))
  have hβ : (fun c => aeval (z c) (-(V * b))) = fun c
      => ((-(V * b)).map (algebraMap ℚ F)).eval (z c) := by
    funext c; rw [eval_map_algebraMap]
  have hdvd : Q ∣ S + adjoin_element_lifting := by
    have h₁ := lagrange_interpolation_degree.power_divisibility_sum z ((-(V * b)).map (algebraMap ℚ F))
    have h₂ : S + adjoin_element_lifting = (S - ((-(V * b)).map (algebraMap ℚ F)) * derivative Q) + adjoin_element_lifting * a.map
        (algebraMap ℚ F) * Q := by
      rw [← hz]
      have : (-(V * b)).map (algebraMap ℚ F) = -(adjoin_element_lifting * b.map (algebraMap ℚ F)) := by
        simp [Polynomial.map_neg, Polynomial.map_mul, hV]
      rw [this]
      linear_combination (-adjoin_element_lifting) * hab'
    rw [h₂]
    exact dvd_add h₁ (dvd_mul_left _ _)
  have total_coeff_degree : degree (S + adjoin_element_lifting) < degree Q := by
    have hq_exists : degree Q = d := by simp [hQ, degree_prod]
    rw [hq_exists, ← mem_degreeLT]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_) ?_
    · exact mem_degreeLT.mpr (lagrange_interpolation_degree.degree_bounded_by_d z c _)
    · exact mem_degreeLT.mpr (degree_sum_fin_lt _)
  have hS : -S = adjoin_element_lifting := by
    have := eq_zero_of_dvd_of_degree_lt hdvd total_coeff_degree
    linear_combination -this
  funext i
  rw [hβ]
  change (-S).coeff i = (v i : F)
  rw [hS]
  simp [adjoin_element_lifting, Fin.val_inj]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
