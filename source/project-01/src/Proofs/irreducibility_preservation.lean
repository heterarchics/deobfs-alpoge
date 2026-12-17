import Proofs.transcendence_witness
import Proofs.mv_poly_degree_irreducibility

set_option autoImplicit false
namespace transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure

theorem irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals := fun _ _ _ _ _ _ _ _ => ⟨fun _ => join_adjoin_refinement, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
