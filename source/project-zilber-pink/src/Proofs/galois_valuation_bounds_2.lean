import Proofs.germ_ideal_height_bounds
import Proofs.abs_val_pow_algebra
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer theta_series_lie_algebra.height_bounds_and_theta_series_approximation
variable {g M : ℕ}

theorem scaled_eval_eq_normalized : @poly_size_bound g = diagonal_torus_element_root_group_frobenius := by
  funext M τ c z
  rw [poly_size_bound, theta_series_height_bounds_and_theta_series_approximation, diagonal_torus_element_root_group_frobenius, index_map_for_local_system, gaussian_integral_series_expansion]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_vec_to_complex_entry, vec_to_int, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem independence_union_theorem_instance : independence_union_theorem := fun g M h4 h a b c d e => by
  rw [scaled_eval_eq_normalized]
  exact theta_product_decomposition_even (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, vec_to_int]; omega

theorem holds_theta_galois_valuation_bounds : height_bounds_and_theta_series_approximation.frame_orthogonality_property := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := directional_log_deriv_expansion h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := kernel_subfield_transcendence_bound h4 h Z c₀ c₁
  unfold coercion_difference two_pow_d_le_D
  rw [scaled_eval_eq_normalized]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem matrix_factorization_bound_instance : matrix_factorization_bound_height_bounds_and_theta_series_approximation := fun g M h4 h => (matrix_factorization_bound_theta_galois_valuation_bounds h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold coercion_difference
  rw [scaled_eval_eq_normalized]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end theta_series_lie_algebra.compatible_complex_real_algebra_structure
