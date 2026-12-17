import Proofs.dual_submodule_transfer

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
theorem field_element_subspace_relation_preservation (k : K) (m0 : galois_analytic_division_framework) : F.ring_hom_commutes := fun D C σ y y' u U U' m c => by
  obtain ⟨u', w, -⟩ := (m0 D (transfer_from_class C) σ y y' u m).1
  have a := k D u u' w U U' c
  exact ⟨a.1, fun V c' => by simpa using (a.2.1 U V c').1, a.2.2.1, fun r => (k D u' u w.symm U' U (a.2.2.2.2 r).1).2.2.2.1⟩
end almost_complex_lattice_automorphic.transfer_structure_congruence
