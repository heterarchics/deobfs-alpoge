import Proofs.primitive_recursive_computability_2
import Proofs.computable_height_framework

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework bounded_height_framework.height_bound_monomial_system

theorem primrec2_pow_primitive_recursive_computability_2 : primrec2_pow_primitive_recursive_computability_3 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primcodable_arithmetic_closure_proof : primcodable_arithmetic_closure := fun _ _ _ _ hf hg =>
  ⟨computable_add_bounded_height_framework hf hg, computable_mul_bounded_height_framework hf hg, computable_pow_bounded_height_framework hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem primcodable_iterated_computable_proof : primcodable_iterated_computable := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem is_computable_two_proof : is_computable_two := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = sub_fin_succ m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (primcodable_iterated_computable_proof (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end bounded_height_framework.E.weak_weight_structure
