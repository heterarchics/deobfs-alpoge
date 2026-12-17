module
public import Proofs.gaussian_theta_transformations_9

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

private def theta_function_kernel {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma theta_series_as_tsum_gaussian_theta_transformations_3 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g N) :
    theta_series_with_shift_gaussian_theta_transformations_3 N τ z c = ∑' n, theta_function_kernel N τ z c n :=
  rfl

private lemma symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma theta_summand_shift_identity {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : derivation_rank_kernel_structure g N)
    (n : Fin g → ℤ) :
    theta_function_kernel N τ (z + shift_vector τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        theta_function_kernel N τ z c (n + p) := by
  set weierstrass_rhs_toK : Fin g → ℂ := fun j => (p j : ℂ)
  set k_sq_plus_k_hilbert_nullstellensatz_core : Fin g → ℂ := fun j => (q j : ℂ)
  set indexed_case : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = indexed_case + α := rfl
  have boolean_component_weight : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = indexed_case + α + weierstrass_rhs_toK := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, indexed_case, α, weierstrass_rhs_toK]
    ring
  have hz : (fun j => (z + shift_vector τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ weierstrass_rhs_toK + k_sq_plus_k_hilbert_nullstellensatz_core := by
    funext j
    simp only [shift_vector, Pi.add_apply, w, weierstrass_rhs_toK, k_sq_plus_k_hilbert_nullstellensatz_core]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = indexed_case ⬝ᵥ k_sq_plus_k_hilbert_nullstellensatz_core := by
    simp [dotProduct, indexed_case, k_sq_plus_k_hilbert_nullstellensatz_core]
  simp only [theta_function_kernel]
  rw [hu, boolean_component_weight, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ weierstrass_rhs_toK indexed_case, symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ weierstrass_rhs_toK α]
  ring

end bounded_height_framework.gaussian_theta_transformations

public section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

theorem theta_quasi_periodicity_main : theta_quasi_periodicity_gaussian_theta_transformations_3 := by
  intro g N τ z p q c hτ
  simp only [theta_series_as_tsum_gaussian_theta_transformations_3, theta_summand_shift_identity hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (theta_function_kernel N τ z c)

end bounded_height_framework.gaussian_theta_transformations

end
