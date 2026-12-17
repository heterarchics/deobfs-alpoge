import Proofs.iterated_power_of_two

namespace bounded_height_framework.E.weak_weight_structure

def primrec2_pow_primitive_recursive_computability_3 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def primcodable_arithmetic_closure : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def primcodable_iterated_computable : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def is_computable_two : Prop := Computable₂ sub_fin_succ

def growth_closure_properties : Prop :=
  ∀ m m' n n' : ℕ, n ≤ sub_fin_succ m n ∧ (m ≤ m' → n ≤ n' → sub_fin_succ m n ≤ sub_fin_succ m' n') ∧
    sub_fin_succ m (sub_fin_succ m' n) = sub_fin_succ (m + m') n ∧
    ∀ a b : ℕ, a ≤ sub_fin_succ m n → b ≤ sub_fin_succ m n →
      a + b ≤ sub_fin_succ (m + 3) n ∧ a * b ≤ sub_fin_succ (m + 3) n ∧ a ^ b ≤ sub_fin_succ (m + 3) n

end bounded_height_framework.E.weak_weight_structure
