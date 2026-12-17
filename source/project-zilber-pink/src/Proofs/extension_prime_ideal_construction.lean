module
public import Proofs.galois_ext_structure_lift
public import Proofs.matrix_congruence_mass_form

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem ext_prime_component_is_prime (p : transcendental_witness L) : p.1.ker_2.IsPrime := RingHom.ker_isPrime p.1.ι

def prime_ideal_membership_witness {P : Nat.Primes} (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_witness_3_3 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.ext_structure_field_ext_galois_submodule P 𝔓 :=
  (ext_structure_field_ext_galois_submodule.omega_S_nonempty h hP 𝔓 h_witness_3_3).some

def ext_prime_ideal_witness (p : transcendental_witness L) : h.ext_structure_field_ext_galois_submodule p.1.P p.1.ker_2 :=
  haveI := ext_prime_component_is_prime p
  h.prime_ideal_membership_witness p.2 p.1.ker_2 (prime_in_ker p.1.ι)

def ext_local_ring_construction (p : transcendental_witness L) : field_bridge_data L (𝓞 L) h.W.M p.1.P p.1.ker_2 :=
  h.truncate_at_j p (h.ext_prime_ideal_witness p).reduction_data (h.ext_prime_ideal_witness p).ε (h.ext_prime_ideal_witness p).hε (h.ext_prime_ideal_witness p).epsilon_minus_one_mem (h.ext_prime_ideal_witness p).hε0 (h.ext_prime_ideal_witness p).hu
    (h.ext_prime_ideal_witness p).hu' (h.ext_prime_ideal_witness p).hcard

def ext_module_construction (p : transcendental_witness L) : reduction_data_field_valuation_galois (h.ext_local_ring_construction p) p.1.ι (h.A.res p.1.P).M :=
  h.build_mass_form_structure p (h.ext_prime_ideal_witness p).reduction_data (h.ext_prime_ideal_witness p).ε (h.ext_prime_ideal_witness p).hε (h.ext_prime_ideal_witness p).epsilon_minus_one_mem (h.ext_prime_ideal_witness p).hε0 (h.ext_prime_ideal_witness p).hu
    (h.ext_prime_ideal_witness p).hu' (h.ext_prime_ideal_witness p).hcard

end Ext

end additive_combinatorics_sieve.Field
