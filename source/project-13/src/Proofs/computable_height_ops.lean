import Proofs.bounded_height_growth_framework

section

noncomputable section
namespace bounded_height_framework
open height_bound_monomial_system

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem computable_add_bounded_height_framework (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_mul_bounded_height_framework (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_pow_bounded_height_framework (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const_bound_expression_positivity (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end bounded_height_framework
