import Proofs.det_charpoly_proportionality

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem trace_property_holds : prop_a1_implication_chain := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : main_arithmetic_geometry_results g C.cardinality_delta_norm_bounds => decomposition_of_ring_element hL hC hk hφ hm (C.ring.mul_mem hφ (config_element_in_ring C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using charpoly_annihilates_eigenvector_component (φ := φ) (v := fun j : main_arithmetic_geometry_results g C.cardinality_delta_norm_bounds => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [algebra_map_mul_hahn_series_eq_smul, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := decomposition_of_ring_element hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← algebra_map_mul_hahn_series_eq_smul, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (card_of_finite_set_eq_g hC), det_proportional_to_charpoly_abstract hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (map_data ρ) (hN j)
    simp only [map_mul, map_add, map_sum, hahn_series_map_ring_hom_smul, hahn_series_map_ring_hom_aeval] at e
    rw [hφ']
    exact e

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
