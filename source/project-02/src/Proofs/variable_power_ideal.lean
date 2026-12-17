module
public import Proofs.algebraic_independence_integrality
public import Proofs.bounded_integral_dependence
public import Proofs.common_root_span_integral
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.bezout_from_domination
open MvPolynomial

theorem variable_power_in_ideal_span {F ι κ : Type} [Field F] [CharZero F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m : ℕ} (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (h0 : ∀ x : ι → AlgebraicClosure F, (∀ k, aeval x (f k) = 0) → x = 0) (b : ι) :
    ∃ N, 1 ≤ N ∧ N ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι ∧ X b ^ N ∈ Ideal.span (Set.range f) := by
  classical
  have delta_bound_hypothesis : ∀ i, X i ∈ (Ideal.span (Set.range f)).radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h0 x fun k => (mem_zeroLocus_iff.1 hx) _ (Ideal.subset_span ⟨k, rfl⟩)
    simp [hx0]
  choose N hN using delta_bound_hypothesis
  have house_pow_le_pow_house : ∀ i, X i ^ (∑ j, N j) ∈ Ideal.span (Set.range f) := by
    intro i
    rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
      (Finset.mem_univ i)), pow_add]
    exact Ideal.mul_mem_left _ _ (hN i)
  have hint := bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle.coefficient_norm_nullstellensatz.homogeneous_vanishing_implies_integral f hm hf house_pow_le_pow_house
  haveI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  obtain ⟨y, hy, hind, h_decomp_2⟩ := independent_span_replacement f hm hf hint
  obtain ⟨N', h1, hN', hmem⟩ := bounded_power_in_ideal y hm (fun l => (hy l).1) hind b (h_decomp_2 b)
  refine ⟨N', h1, hN', ?_⟩
  refine Ideal.span_le.2 ?_ hmem
  rintro _ ⟨l, rfl⟩
  exact (Submodule.span_le (p := (Ideal.span (Set.range f)).restrictScalars F)).2
    (fun z hz => Ideal.subset_span hz) (hy l).2

end valuation_height_bounds_3.derivation_height_main.bezout_from_domination
