import Proofs.adic_nullstellensatz_height
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework

theorem monotone_height_and_lattice_definitions_2 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : number_field_smoothness d ι κ n s k J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : number_field_smoothness d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 left_kernel_of_one_minus_eps).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk

theorem composed_uniform_bound_height_and_lattice_definitions_2 : composed_uniform_bound_height_and_lattice_definitions_3 := by
  intro B combined_degree_bound_bounded_height_framework hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  have hsq : k * k ≤ combined_degree_bound_bounded_height_framework k := by rw [← pow_two]; exact hO.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_bounded_height_framework k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans degree_le_x) (reduction_coordinate_height_dichotomy.trans degree_le_x)
  refine monotone_height_and_lattice_definitions_2 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy hC) ?_ ?_
  · unfold composed_bound
    nlinarith [Nat.zero_le (B (combined_degree_bound_bounded_height_framework k)), Nat.zero_le (combined_degree_bound_bounded_height_framework k)]
  · unfold composed_bound
    nlinarith [Nat.zero_le (B (combined_degree_bound_bounded_height_framework k)), Nat.zero_le (combined_degree_bound_bounded_height_framework k)]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
