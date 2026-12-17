import Proofs.existential_witness_extraction
import Proofs.ackermann_growth_bounds
import Proofs.lie_complexification_det

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic
variable {D : data_bundle_almost_complex_lattice_automorphic} {R j k : ℕ} {z : ℂ}
theorem shifted_value {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq A_composition_law_bounded_growth_height_transcendence) e, h.2⟩
theorem p_lifts_to_ring {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem p_adic_prime_nonzero {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨base_three_property_automorphism_valuation_transfer h.1, h.2⟩
theorem monotone_nat_index {R' : ℕ} (h : vanishing_ideal_cone_geometry R z) (e : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem det_natAbs_bound_lie_algebra_determinant_bounds_3 (B : growth_param_conditions R) (h : spectral_gap_data D R) : (transpose_relation D.L ℤ).det.natAbs ≤ A 6 R := (det_natAbs_bound_lie_algebra_determinant_bounds_2 h.2).trans
  (filter_mul_step B (A_factorial_bound B (base_three_property_automorphism_valuation_transfer h.1)) (nat_poly_bound_growth_bound_predicates B (filter_mul_step B (base_three_property_automorphism_valuation_transfer h.1) (filter_mul_step B (base_three_property_automorphism_valuation_transfer h.1) (filter_mul_step B (base_three_property_automorphism_valuation_transfer le_rfl) (base_three_property_automorphism_valuation_transfer le_rfl)))) (base_three_property_automorphism_valuation_transfer h.1)))
end fast_growing_bounds_algebraic.gl_scaling_invariance
