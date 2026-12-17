import Proofs.adic_ring_units

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : PerfectoidData e) {d j : ℕ} {y : r.O}

open Polynomial in
theorem integrality_transfer_through_injective_map (wt : loc_global_hypotheses) (n : ℕ) (P : (localization_at_prime_derivation_existence_localization r)[X]) (d : P.natDegree < n) (P0 : P ≠ 0) (h : aeval y P = 0) : y ∈ localization_at_prime_derivation_existence_localization r := by
  have := affine_set r
  have := valuation_ring_char_zero r
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    have d0 : P.natDegree ≠ 0 := fun z => P0 (by
      rw [eq_C_of_natDegree_eq_zero z] at h ⊢
      rw [show P.coeff 0 = 0 from Subtype.ext ((aeval_C y _).symm.trans h), C_0])
    by_cases z : aeval y (derivative P) = 0
    · exact ih _ ((natDegree_derivative_lt d0).trans_le (Nat.le_of_lt_succ d)) (mt natDegree_eq_zero_of_derivative_eq_zero d0) z
    obtain ⟨a, v, q, approx_norm⟩ := bounded_factorial_instance r z
    obtain ⟨y₀, m, w, rfl⟩ := exp_ad_in_closure r (a + 1) y
    have ev : ∀ Q : (localization_at_prime_derivation_existence_localization r)[X], aeval y₀ Q ∈ localization_at_prime_derivation_existence_localization r := fun Q => (aeval_algebraMap_apply r.O (⟨y₀, m⟩ : localization_at_prime_derivation_existence_localization r) Q).symm ▸ Subtype.prop _
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (y₀ + p ^ (a + 1) * w) y₀ ((derivative P).map (algebraMap _ r.O))
    rw [eval_map_algebraMap, eval_map_algebraMap, q] at hc
    have c1 : aeval y₀ (derivative P) = p ^ a * (v - p * (w * c)) := by linear_combination -hc
    obtain ⟨i, inverse_right_mul_eq_one, hi⟩ := unit_inverse_in_bounded_subring r wt (bounded_denominator_closed_under_p r a (c1 ▸ ev _)) (isUnit_add_mem_ideal r.local_ring_lift_condition.1.2 (unit_of_not_dvd_O r approx_norm) ⟨-(w * c), by ring⟩)
    have le : localization_at_prime_derivation_existence_localization r ≤ localization_at_prime_derivation_existence_localization r ⊔ Subring.closure {w} := le_sup_left
    have complement_wrt_subalgebra_sup : w ∈ localization_at_prime_derivation_existence_localization r ⊔ Subring.closure {w} := le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
    obtain ⟨k, hk⟩ := (P.map (Subring.inclusion le)).binomExpansion ⟨y₀, le m⟩ ⟨p ^ (a + 1) * w, mul_mem (pow_mem (natCast_mem _ p) _) complement_wrt_subalgebra_sup⟩
    have t : ∀ (Q : (localization_at_prime_derivation_existence_localization r)[X]) x, ((Q.map (Subring.inclusion le)).eval x).1 = aeval x.1 Q := fun Q x => by
      rw [eval_map]; exact hom_eval₂ Q _ (Subring.subtype _) x
    have hk' := congrArg Subtype.val hk
    rw [derivative_map, t, Subring.coe_add, Subring.coe_add, Subring.coe_add, Subring.coe_mul, Subring.coe_mul, t, t,
      SubmonoidClass.coe_pow] at hk'
    dsimp only at hk'
    rw [h, c1] at hk'
    have m1 : aeval y₀ P = p ^ (2 * a + 1) * -((v - p * (w * c)) * w + p * (k.1 * w ^ 2)) := by linear_combination -hk'
    have m0 := bounded_denominator_closed_under_p r (2 * a + 1) (m1 ▸ ev P)
    exact add_mem m (mul_mem (pow_mem (natCast_mem _ p) _) (coordinate_in_W_one r (neg_mem (mul_mem inverse_right_mul_eq_one m0))
      (neg_mem (mul_mem (le inverse_right_mul_eq_one) (mul_mem k.2 (pow_mem complement_wrt_subalgebra_sup 2)))) (by linear_combination -w * hi)))
theorem complete_subfield_norm_equality (wt : loc_global_hypotheses) : algebraic_range_condition := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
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
