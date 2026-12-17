import Proofs.p_adic_ring_extension

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
def root_of_unity_uniqueness : Prop := universal_analytic_vector_field_property fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), has_relatively_compact_range p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end almost_complex_lattice_automorphic.integral_extension_automorphism
