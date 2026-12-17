import Proofs.iterated_power_of_two

namespace bounded_height_framework.E.weak_weight_structure

def primrec2_pow_primitive_recursive_computability_3 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def computable_arithmetic_closure : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end bounded_height_framework.E.weak_weight_structure
