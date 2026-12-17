import Proofs.schmidt_bogomolny_height
import Proofs.computable_arithmetic

namespace bounded_height_framework.height_bound_counting_lift

open decomposition_data_divisor_weight_renamings.computability_of_parameters

theorem ackermann_growth_function_computable : Computable ack_growth_function :=
  (computable₂_ack.comp (Computable.const 12)
    (computable_addition_computable_function_arithmetic Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem computable2_add : Computable₂ fun g d : ℕ => ack_growth_function (g + d) :=
  (ackermann_growth_function_computable.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem scaled_ack_bound_computable : Computable scaled_ackermann_bound :=
  (computable_mul_nat_computable_function_arithmetic Computable.id (computable_frame_density_bound ackermann_growth_function_computable)).of_eq fun _ => rfl

theorem computable_binary_op_instance : Computable₂ lifted_ackermann_bound :=
  (computable_mul_nat_computable_function_arithmetic Computable.fst
    ((computable_lift ackermann_growth_function_computable computable2_add).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end bounded_height_framework.height_bound_counting_lift
