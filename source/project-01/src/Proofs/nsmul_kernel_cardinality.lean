import Proofs.additive_spec_hom

namespace axiom_bundle

open NumberField IsDedekindDomain galois_stabilizer_arithmetic Height

def nsmul_surjective_kernel_card : Prop :=
  ∀ (K : field_structure_def) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup A) n).ker = n ^ (2 * dim A)

end axiom_bundle
