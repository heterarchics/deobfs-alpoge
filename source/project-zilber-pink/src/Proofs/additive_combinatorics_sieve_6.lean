module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

structure hypothesis_structure_additive_combinatorics_sieve : Prop where
  arith : ∃ A : matroid_structure_entropy_decomposition_determinant_3, sup_preservation_prop A
  degree : ∀ A : matroid_structure_entropy_decomposition_determinant_3, Nonempty (entropy_structure A)
  f_prime_additive : ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A), d.good_curve_structure 2000
  implies_cohomological_bound_hypotheses_3 : prime_interval_and_condition_prop

theorem nonempty_construction_additive_combinatorics_sieve (h : hypothesis_structure_additive_combinatorics_sieve) : Nonempty main_construction_data_additive_combinatorics_sieve := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : algebraic_closure_zmod P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (core_nonempty_probabilistic_independence_bounds_3 (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, dense_data_structure (p := (P : ℕ)) (core P).W' := fun P =>
    (dirichlet_data_nonempty (W := (core P).W')).some
  exact ⟨⟨A, d, h.f_prime_additive A d, hA, h.implies_cohomological_bound_hypotheses_3, core, digits, fun P hP => (entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_existence (digits P) hP).some⟩⟩

end additive_combinatorics_sieve
