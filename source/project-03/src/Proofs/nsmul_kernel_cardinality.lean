import Proofs.additive_spec_hom

namespace kz_exponential_property

open NumberField IsDedekindDomain galois_stabilizer_arithmetic Height

def nsmul_surjective_kernel_card : Prop :=
  ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := main_structure_unitary_approximation_setup A) n).ker = n ^ (2 * dim A)

end kz_exponential_property
