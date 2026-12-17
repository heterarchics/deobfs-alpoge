import Proofs.field_separation_computability
import Proofs.transcendental_extensions
import Proofs.germ_at_infinity_star

namespace number_field_discriminant_height_bounds

theorem padic_algcl_valuation_equiv (p : ℕ) [Fact p.Prime] (φ : arith_formula) (v : ℕ → PadicAlgCl p) :
    φ.truncation_cone_approximation p v ↔ φ.representable (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | multi_poly_index_map l φ ih => exact ih _

theorem prime_witness_computable_instance : prime_witness_computable_pred := by
  classical
  obtain ⟨embed_single_coord, h1, h2⟩ := computable_extension_witness
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : arith_formula), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (embed_single_coord (p, n)).representable P O v) → φ.representable P O fun _ => 0) ↔ φ.truncation_cone_approximation p fun _ => 0 := by
    intro p _ φ
    rw [padic_algcl_valuation_equiv]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (padic_alg_closure_satisfies_property p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := exists_equivalent_field_with_trivial_zero_set ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, box_power, box_scalar_multiple⟩ := exists_equivalent_field_with_trivial_zero_set (padic_alg_closure_satisfies_property p)
    exact (a2 φ).2 ((equiv_map_independence box_power a1 φ).1 ((box_scalar_multiple φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := prime_ideal_containment_set.computable_pred_prime Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : arith_formula),
      φ.arith_term_encode = x.2 ∧ φ.truncation_cone_approximation x.1 fun _ => 0 :=
    (recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 hp.to_re (valid_representer_dup h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (recursively_enumerable_predicates_2.repred_or_recursively_enumerable_predicates_3 hp.not.to_re (recursively_enumerable_predicates_2.repred_or_recursively_enumerable_predicates_3 (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 computable_pred_exists_formula Computable.snd).not.to_re
    (recursively_enumerable_predicates_2.redpred_comp_computable re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := formula_code_injective (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : arith_formula, φ.arith_term_encode = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end number_field_discriminant_height_bounds
