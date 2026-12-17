module
public import Proofs.galois_torsion_height

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField
open scoped Classical

def divisibility_of_discriminant_conjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : valuation_height_bounds_4.weierstrass_points_algebraic_closure W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      galois_action_on_weierstrass_points W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ local_deficiency w (j_invariant_variant W) → 3 ∣ local_deficiency w W.Δ

def valuation_properties_2 : Prop := p_torsion_product_number_field_valuation_height_bounds_5_3 → variable_change_x_scaling → divisibility_of_discriminant_conjecture

def galois_torsion_endomorphism : Prop :=
  divisibility_of_discriminant_conjecture → galois_fixed_torsion_statement → matrix_order_three_implies_identity → weierstrass_points_galois_action → modular_character_sum →
    rep_mod_p_satisfies_condition → elliptic_curve_height_bound_valuation_height_bounds_5_4 → discriminant_divisibility_by_three

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
