module

public import Proofs.signed_nat_list_polynomials

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

private lemma find_is_computable (hc : search_is_primitive_recursive_kahler_differential_scheme_theory_2) (h : total_search_exists) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma partial_sum_find_computable (hc : search_is_primitive_recursive_kahler_differential_scheme_theory_2) (h : total_search_exists) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have reduce_polynomial_identity_to_S : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((find_is_computable hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) reduce_polynomial_identity_to_S).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem bounded_sum_computable_kahler_differential_scheme_theory_3 : bounded_sum_computable_kahler_differential_scheme_theory_2 := fun hc h =>
  (partial_sum_find_computable hc h).comp Computable.succ |>.of_eq fun _ => rfl

end bounded_height_framework.V.extended_scheme_height_properties
