import Proofs.adic_root_completeness
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : PerfectoidData e) {d j : ℕ} {y : r.O}
theorem opaque_theorem (wt : loc_global_hypotheses) : level_one_integral_property := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ localization_at_prime_derivation_existence_localization r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact mem_A_of r 0 s⟩
  exact integrality_transfer_through_injective_map r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := main_result_lp (unit_of_not_dvd wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := pair_well_formed r u (mul_mem (tau_pow_mem_A r (i + a + b) (a + b)) (mem_A_of r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.nat_poly_bound_growth_bound_predicates.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (tau_pow_mem_A r _ a) w⁻¹.1.2) (mem_A_of r _ _)⟩⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
