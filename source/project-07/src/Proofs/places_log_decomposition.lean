module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField

private lemma finitely_many_primes_with_nonunit_valuation (prime_count_in_range : finite_places_bijection_primes) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | weighted_norm_adelic_transcendence_setup (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := prime_count_in_range
  have h : (Function.mulSupport fun w : FinitePlace ℚ => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have h_set_eq_singleton : {q : Nat.Primes | weighted_norm_adelic_transcendence_setup (some q) x ≠ 1} = e.symm ⁻¹' Function.mulSupport fun w : FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_set_eq_singleton]
  exact h.preimage e.symm.injective.injOn

theorem places_bijection_implies_log_decomposition_result : places_bijection_implies_log_decomposition := by
  classical
  intro prime_count_in_range B τ _ _ j u hu b
  obtain ⟨e, he⟩ := prime_count_in_range
  have hfin : (Function.support fun q : Nat.Primes =>
      Real.log (weighted_norm_adelic_transcendence_setup (some q) (j (b (some q)))) - (some q).elim 0 fun q =>
        if ∃ k, weighted_norm_adelic_transcendence_setup (some q) (u (b (some q)) k) ≠ 1 then Real.log (q : ℕ) else 0).Finite := by
    have hS : ∀ β : B, {q : Nat.Primes | j β ≠ 0 ∧ weighted_norm_adelic_transcendence_setup (some q) (j β) ≠ 1}.Finite := fun β => by
      by_cases h0 : j β = 0
      · simp [h0]
      · exact (finitely_many_primes_with_nonunit_valuation ⟨e, he⟩ h0).subset fun q hq => hq.2
    refine (Set.finite_iUnion fun β : B => (hS β).union
      (Set.finite_iUnion fun k : τ => finitely_many_primes_with_nonunit_valuation ⟨e, he⟩ (hu β k))).subset ?_
    intro q hq
    by_contra hq'
    apply hq
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and, not_not] at hq'
    obtain ⟨h1, h2⟩ := hq' (b (some q))
    have nonvanishing_log_representation : Real.log (weighted_norm_adelic_transcendence_setup (some q) (j (b (some q)))) = 0 := by
      by_cases h0 : j (b (some q)) = 0
      · simp [h0, weighted_norm_adelic_transcendence_setup]
      · rw [h1 h0, Real.log_one]
    simp [nonvanishing_log_representation, h2]
  have key := finsum_option (M := ℝ) (f := fun w : Option Nat.Primes =>
    Real.log (weighted_norm_adelic_transcendence_setup w (j (b w))) - w.elim 0 fun q =>
      if ∃ k, weighted_norm_adelic_transcendence_setup w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0) hfin
  refine ⟨fun _ => b none, fun w => b (some (e w)), ?_⟩
  rw [key]
  unfold height_sum_diophantine_approximation_framework_2_2
  congr 1
  · simp [Rat.infinitePlace_apply, weighted_norm_adelic_transcendence_setup]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2, Option.elim_some]

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
