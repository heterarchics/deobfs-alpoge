module
public import Proofs.composite_bound_functions
public import Proofs.additive_hom_lattice_containment

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem main_result_orbit_bound_to_lattice_existence : orbit_bound_to_lattice_existence := by
  intro C hC h_congruence_2 h_bound_35 W L M f a hΔ hL hM delta_mul_integral h_lift_bound
  obtain ⟨m, hm1, h_product_lower_bound, hm⟩ := h_congruence_2 W M f a hM delta_mul_integral h_lift_bound
  have hconst := (h_bound_35 M f a hM h_lift_bound).2.2.1
  obtain ⟨t, height_eq_one_when_in_ring, h_teichmuller_zero, ht⟩ := additive_hom_lattice.bounded_discrete_set_implies_lattice_containment (period_function a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl delta_mul_integral h_lift_bound t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast h_product_lower_bound
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end valuation_height_bounds_4
