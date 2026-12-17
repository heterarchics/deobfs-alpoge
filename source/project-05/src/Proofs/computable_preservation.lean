module
public import Proofs.computable_height_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

namespace T_derived_computability

theorem computable_shift_first_arg {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem computable_binary_of_binary_preservation {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (resultant_bound_coeff T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (computable_shift_first_arg hT)

theorem computable_unary_of_binary_preservation {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (auxiliary_T_evaluation T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end T_derived_computability

open T_derived_computability in
theorem namespace_is_computable_height_bound_parameters : T_derived_computability := fun _ hT =>
  ⟨computable_binary_of_binary_preservation hT, computable_unary_of_binary_preservation hT⟩

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
