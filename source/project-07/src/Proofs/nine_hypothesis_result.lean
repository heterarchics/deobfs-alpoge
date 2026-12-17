module
public import Proofs.sl2_mod_p_determinant
public import Proofs.holomorphic_factorization_sl2z
public import Proofs.sl2z_orbit_decomposition
public import Proofs.sl2_zmod_j_function_bound

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem nine_hypothesis_conclusion (hF : fourier_analytic_identities) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (hSt : stabilizer_cardinality_formula)
    (hI : liu_zhang_bound_statement) (hL : lift_count_lower_bound_statement)
    (hH : orbit_height_sum_bound_valuation_height_bounds_5_2) (hD : sigma_log_exp_sum_bound_valuation_height_bounds_5_3) (hS : j_invariant_growth_bound_valuation_height_bounds_5_3) : prime_zmod_existence_of_solution := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.existence_of_configuration_valuation_height_bounds_5 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      equiv_index := h.equiv_index
      level := h.level
      tensor := h.tensor
      twist := h.twist
      isometry_equivariance_of_bilinear_form := h.isometry_equivariance_of_bilinear_form
      construct_lattice_data := h.construct_lattice_data
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.ne_zero_of_equiv hF left_kernel_of_one_minus_eps hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size left_kernel_of_one_minus_eps hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end valuation_height_bounds_4
