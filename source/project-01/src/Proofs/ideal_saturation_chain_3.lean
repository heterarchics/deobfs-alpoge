import Proofs.irreducibility_framework
import Proofs.integral_valuation_bounds_2

set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems

theorem main_implication_chain_ideal_saturation_main_theorems_2 : auxiliary_data_spectral_sl2_analytic → valuation_property_implies_evaluation_property → unit_scaling_matrix_integrality → bounded_denominator_existence_ideal_saturation_main_theorems → denominator_clearing_with_matrix := by
  intro o reduction_map_nonvanishing_coefficient qs theta_function_term_theta_series_analytic_framework s N n d a b r index_three
  obtain ⟨c, hc⟩ := theta_function_term_theta_series_analytic_framework s N n d a b r
  refine ⟨c ^ (a * (n + 1) + b + 1) + (c * (a * (n + 1) + b + 1) + r), fun K _ _ M F g H hr H1 hF fa hH => ?_⟩
  obtain ⟨hF', e⟩ := ((o.h_invariance_props s N n d a b K F).1 hF).1 g
  obtain ⟨D, norm_quotient_bound, hD, galois_topology_filter⟩ := hc K _ H hr H1 hF' hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := integral_valuation_bounds.hermitian_norm hα (hH α).1 H1 (hH α).2 hr
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, integral_valuation_bounds.size H1 hD hm, fun O hO => ?_⟩
  replace fa := fa O hO
  have ex_mem_degree_sum := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, witt_ideal, (o.sat N K _).2.1] at ex_mem_degree_sum
  obtain ⟨t, ht⟩ := qs N n d a b K O D (witt_ideal d F) g index_three (natCast_mem O D) ex_mem_degree_sum (reduction_map_nonvanishing_coefficient s N n d a b K O F fa) (e ▸ galois_topology_filter O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.matrix_substitution_polynomial s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.matrix_substitution_polynomial s N K F).2.2.2.1 d hF.additive_map_vanishes_on_closure).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := integral_valuation_bounds.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (integral_valuation_bounds.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.matrix_substitution_polynomial s N K (matrix_substitution_polynomial g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => integral_valuation_bounds.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.matrix_substitution_polynomial s N K _).2.2.2.1 d hF'.additive_map_vanishes_on_closure).2.1, (o.matrix_substitution_polynomial s N K F).2.1, g.mul_inv, (o.matrix_substitution_polynomial s N K F).1, coeff_C_mul] at h3
  have h4 := integral_valuation_bounds.exists_root_extending_independent_tuple O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end ideal_saturation_main_theorems
