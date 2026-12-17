module
public import Proofs.supersingular_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4

def weierstrass_curve_example : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def all_primes_3mod4_satisfy_supersingular_condition_modular_forms_eisenstein_galois_2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → supersingular_reduction_condition weierstrass_curve_example p

def p_torsion_implies_primes_3mod4_supersingular : Prop := p_torsion_product_number_field_valuation_height_bounds_5_3 → all_primes_3mod4_satisfy_supersingular_condition_modular_forms_eisenstein_galois_2

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
