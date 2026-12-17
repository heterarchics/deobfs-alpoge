module
public import Proofs.computable_height_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

namespace computability_projections

theorem computable_projection_computability_projections {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => auxiliary_T_evaluation T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem computable_scaled_projection {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (auxiliary_T_evaluation T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (computable_projection_computability_projections hT))

theorem computable_composed_function (hB : computability_computable_height_bound_parameters_3) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => composite_bound_param_computable_height_bound_parameters x.1 x.2.1 (auxiliary_T_evaluation T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, auxiliary_T_evaluation T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (computable_projection_computability_projections hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end computability_projections

open computability_projections in
theorem main_computability_result_computable_height_bound_parameters :
    ∀ (_ : primitive_recursive_operations) (_ : computability_computable_height_bound_parameters_3), computability_projections := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((computable_scaled_projection hT).pair (computable_composed_function hB hT)))))).of_eq
    fun _ => rfl

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
