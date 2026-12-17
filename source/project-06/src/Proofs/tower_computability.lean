module
public import Proofs.algebraic_independence_bounding_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding

namespace computable_tower_goodness_implication

private theorem sum_range_eq_nat_rec_computability_of_partial_sums_and_iterates (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_partial_sum_computability_of_partial_sums_and_iterates {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_range_eq_nat_rec_computability_of_partial_sums_and_iterates]
  have reduce_polynomial_identity_to_S : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) reduce_polynomial_identity_to_S

private theorem tower_bound_computability {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} (hB : Computable B) (hs : Computable combined_degree_bound_bounded_height_framework) :
    Computable (tower_base_function B combined_degree_bound_bounded_height_framework) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((computable_partial_sum_computability_of_partial_sums_and_iterates ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem computable_iterated_apply_algebraic_independence_bounding (hj : computability_preservation_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (iterated_99_composition^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end computable_tower_goodness_implication

open computable_tower_goodness_implication in
theorem computability_goodness_implication_instance : computable_tower_goodness_implication := by
  intro hj B combined_degree_bound_bounded_height_framework hB hs cubic_diophantine_bound_for_helper_fn
  have boolean_component_weight : Computable (tower_iterate B combined_degree_bound_bounded_height_framework) := computable_iterated_apply_algebraic_independence_bounding hj (tower_bound_computability hB hs) 7
  exact ⟨boolean_component_weight, tower_iterate B combined_degree_bound_bounded_height_framework, shifted_bound_function_algebraic_independence_bounding (tower_iterate B combined_degree_bound_bounded_height_framework), boolean_component_weight,
    boolean_component_weight.comp₂ Primrec.nat_add.to_comp, cubic_diophantine_bound_for_helper_fn.2.1⟩

end bounded_height_framework.V.algebraic_independence_bounding
