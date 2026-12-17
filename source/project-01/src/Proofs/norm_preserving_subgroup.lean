import Proofs.additive_spec_hom

namespace axiom_bundle

open NumberField galois_stabilizer_arithmetic
variable {K : field_structure_def}

def padic_data.decode_list_nat {w : rule_entry K} (E : padic_data w) : Subgroup (stabilizer_of_intermediate_field K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev padic_data.valuation_ring_contraction {w : rule_entry K} (E : padic_data w) (g : stabilizer_of_intermediate_field K) : Prop := p_adic_power_condition E.e 1 g.1

variable [NumberField K]
end axiom_bundle
