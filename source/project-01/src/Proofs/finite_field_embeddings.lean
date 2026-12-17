import Proofs.field_extension_decomposition

set_option autoImplicit false
namespace derivation_approximation_framework
open GT

def bounded_intermediate_subfields : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | transcendence_basis_derivation_property k W}.Finite
def rational_point_structure : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → transcendence_basis_derivation_property k W → Finite (W →ₐ[k] K)

end derivation_approximation_framework
