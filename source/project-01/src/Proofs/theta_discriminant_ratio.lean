import Proofs.height_bound_galois_lift
import Proofs.discriminant_log_bound_2
import Proofs.discriminant_ramification_bounds
import Proofs.discriminant_local_ring_bounds
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.P_instance : theta_abelian_variety_heights.discriminant_ratio_bound_theta_abelian_variety_heights := by
  intro K L _ _ N le theta_nonvanishing_bound h
  letI : Algebra K L := (IntermediateField.inclusion le).toAlgebra
  refine theta_abelian_variety_heights.P.discriminant_log_bound.from_avg K L theta_nonvanishing_bound elliptic_torsion_conjecture.F.discriminant_and_local_ring_bounds.discriminant_factorization_bound fun v c => discriminant_bound_number_field.ramification_index_one_under_splitting (fun _ => rfl) v ?_
  rintro g ⟨E, a⟩
  refine h _ (AlgEquiv.ofRingEquiv (f := g.1) fun q => map_ratCast g.1 q) (fun m => c ?_) (fun x => g.2 x x.2) ⟨E.p, E.prime, E.e, E.above, fun z l => ?_⟩
  · have k : algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) N ∈ v.asIdeal := m
    rwa [map_natCast] at k
  · have k := a z l
    rw [pow_one] at k
    exact k
