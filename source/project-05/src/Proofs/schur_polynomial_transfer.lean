module
public import Proofs.power_bound_function
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem schur_polynomial_nonvanishing_transfer {G : ℕ → ℕ} (hnorm : size_bound_class.polynomial_restriction_existence G) (h_jacobian_val_bounds : size_bound_class.coordinate_complexity_bound G)
    (hgen : Field.jacobian_determinant_nonvanishing) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) (hρ : ∀ i ∉ T, bounded_height_number_field_structure m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : structure_equivalence_under_substitution w x) (norm_rho_w_lt : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (exists_orthogonal_nilpotent_element : ¬ bounded_algebraic_dependence (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : bounded_height_number_field_structure m h) (kernel_nonzero : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro house_zero_eq_zero_house_function_and_theta_polynomials
  apply exists_orthogonal_nilpotent_element
  have h_jacobian_bound_2 : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w := hgen ι K F T ρ w x hw norm_rho_w_lt hx
  have halg : ∀ l, bounded_dependence_with_constant (G m) (fun t : T => w t) (w l) :=
    h_jacobian_val_bounds m ι K T ρ w hcard hρ h_jacobian_bound_2
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_remaining_13⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => bounded_dependence_with_constant.mono (le_max_right _ _) (halg l)) (bounded_height_number_field_structure.mono (le_max_left _ _) hh) kernel_nonzero
  exact ⟨H, h_alg_indep_apply, h_second_component_16, h_remaining_13 F x hw house_zero_eq_zero_house_function_and_theta_polynomials⟩

end valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding
