module
public import Proofs.weighted_homogeneous_substitution
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

public theorem germ_transfer_statement_instance : germ_transfer_statement := by
  intro G E s s' ι _ w T off F _ x hG hS bounded_submodule_family hy hoff hw hx h0
  have hmono : ∀ {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ}, e ≤ e' → bounded_height_number_field_conditions e P → bounded_height_number_field_conditions e' P :=
    fun he hP => ⟨hP.1.trans he, hP.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  have hw' : ∀ l, bounded_dependence_with_constant (s + s') E.y (w l) := fun l => by
    obtain ⟨H, hH, hb, h⟩ := bounded_submodule_family.2.2 l
    exact ⟨H, hH, hmono (Nat.le_add_right _ _) hb, h⟩
  obtain ⟨H, hH, hb, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hS.1.2.2.2.2.2.2.2.2.1 E (s + s') ι w T off hy hw'
    (hmono (Nat.le_add_left _ _) hoff) hw
  exact ⟨H, hH, hmono (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) hb, house_zero_eq_zero_house_function_and_theta_polynomials F x hx h0⟩

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
