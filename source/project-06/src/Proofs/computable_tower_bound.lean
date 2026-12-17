import Proofs.height_bound_statements

namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open bounded_height_framework.V.algebraic_independence_bounding (iterated_99_composition)

namespace computable_sum_iterate

private theorem sum_range_as_nat_rec (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_partial_sum_computable_sum_iterate {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_range_as_nat_rec]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem tower_bound_computability {B : ℕ → ℕ} (hB : Computable B) : Computable (tower_base_function B) := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have house_pow_le_pow_house : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (bound_add_diophantine_approximation_bounds_7 2) (bound_add_diophantine_approximation_bounds_7 2)
  exact Primrec.nat_add.to_comp.comp house_pow_le_pow_house ((computable_partial_sum_computable_sum_iterate hB).comp (bound_add_diophantine_approximation_bounds_7 1))

private theorem computable_iterate_computable_sum_iterate (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.computability_preservation_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (iterated_99_composition^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact left_kernel_of_one_minus_eps _ ih

end computable_sum_iterate

open computable_sum_iterate in
theorem computability_preserved_under_tower_map : computable_sum_iterate := fun left_kernel_of_one_minus_eps _ hB =>
  computable_iterate_computable_sum_iterate left_kernel_of_one_minus_eps (tower_bound_computability hB) 7

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
