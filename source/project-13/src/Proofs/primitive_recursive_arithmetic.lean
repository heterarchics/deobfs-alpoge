import Proofs.primitive_recursive_arithmetic_2
import Proofs.computable_height_ops

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework bounded_height_framework.height_bound_monomial_system

theorem primrec2_pow_primitive_recursive_computability_2 : primrec2_pow_primitive_recursive_computability_3 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_arithmetic_closure_holds : computable_arithmetic_closure := fun _ _ _ _ hf hg =>
  ⟨computable_add_bounded_height_framework hf hg, computable_mul_bounded_height_framework hf hg, computable_pow_bounded_height_framework hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

end bounded_height_framework.E.weak_weight_structure
