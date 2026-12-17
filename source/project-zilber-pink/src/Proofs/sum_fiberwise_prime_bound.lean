module
public import Proofs.sieve_truncated_sequence
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem sum_biUnion_le_sum_fiberwise {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem sum_log_primes_le_log_m_prime_norm_arithmetic_bounds (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have H_product_rule : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) H_product_rule
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by
    exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem inj_on_zmod_modulus_bound (ω : prime_weight_structure) {N : Finset ℤ} {s : ℤ} {Hn : ℝ} (term_cwfroh : 1 ≤ Hn)
    (hN : ∀ v ∈ N, |(v : ℝ)| ≤ Hn) (hs : s ∉ N) (h_exp_bound_20 : |(s : ℝ)| ≤ Hn) :
    ω.weight_exception_sum_bound (((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ) fun P =>
      Set.InjOn (fun v : ℤ => (v : ZMod (P : ℕ))) (insert s N : Finset ℤ) := by
  classical
  set M : Finset ℤ := insert s N with hM
  have hMb : ∀ v ∈ M, |(v : ℝ)| ≤ Hn := by
    intro v boolean_component_weight
    rw [hM, Finset.mem_insert] at boolean_component_weight
    rcases boolean_component_weight with rfl | boolean_component_weight
    exacts [h_exp_bound_20, hN v boolean_component_weight]
  have h_card_bound_8 : (M.card : ℝ) = N.card + 1 := by
    rw [hM, Finset.card_insert_of_notMem hs]
    push_cast
    ring
  let option_condition : ℤ × ℤ → Finset Nat.Primes := fun p => ω.S.filter fun P => (P : ℕ) ∣ (p.1 - p.2).natAbs
  have h_lift_preserves_pair : ∀ p ∈ M.offDiag, ∑ P ∈ option_condition p, ω.w P ≤ Real.log (2 * Hn) / ω.Λ := by
    intro p hp
    obtain ⟨h1, h2, kernel_nonzero⟩ := Finset.mem_offDiag.1 hp
    have hm : (p.1 - p.2).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.2 kernel_nonzero
    have h_abs_m_eq : (((p.1 - p.2).natAbs : ℕ) : ℝ) ≤ 2 * Hn := by
      rw [Nat.cast_natAbs]
      push_cast
      have := abs_sub (p.1 : ℝ) (p.2 : ℝ)
      have := hMb _ h1
      have := hMb _ h2
      linarith
    have nonvanishing_log_representation := sum_log_primes_le_log_m_prime_norm_arithmetic_bounds (option_condition p) hm fun P hP => (Finset.mem_filter.1 hP).2
    calc ∑ P ∈ option_condition p, ω.w P ≤ ∑ P ∈ option_condition p, Real.log (P : ℕ) / ω.Λ :=
          Finset.sum_le_sum fun P hP => ω.schwarz_lemma_with_log_term P (Finset.mem_filter.1 hP).1
      _ = (∑ P ∈ option_condition p, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
      _ ≤ Real.log (2 * Hn) / ω.Λ := by
          apply div_le_div_of_nonneg_right _ ω.h_lambda_positive.le
          refine nonvanishing_log_representation.trans (Real.log_le_log ?_ h_abs_m_eq)
          exact_mod_cast Nat.pos_of_ne_zero hm
  have hcard : (M.offDiag.card : ℝ) ≤ ((N.card : ℝ) + 1) ^ 2 := by
    rw [← h_card_bound_8, sq]
    exact_mod_cast (Finset.offDiag_card M).le.trans (Nat.sub_le _ _)
  have hL : 0 ≤ Real.log (2 * Hn) / ω.Λ :=
    div_nonneg (Real.log_nonneg (by linarith)) ω.h_lambda_positive.le
  unfold prime_weight_structure.weight_exception_sum_bound
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := M.offDiag.biUnion option_condition) ?_
    fun P _ _ => ω.nonneg P) ?_
  · intro P hP
    simp only [Finset.mem_filter, Set.InjOn, not_forall] at hP
    obtain ⟨h_weighted_homog_sum, a, ha, b, hb, hab, kernel_nonzero⟩ := hP
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, kernel_nonzero⟩, Finset.mem_filter.2 ⟨h_weighted_homog_sum, ?_⟩⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub b a (P : ℕ)).1 hab.symm
    exact Int.natCast_dvd.1 h
  · calc ∑ P ∈ M.offDiag.biUnion option_condition, ω.w P ≤ ∑ p ∈ M.offDiag, ∑ P ∈ option_condition p, ω.w P :=
          sum_biUnion_le_sum_fiberwise _ _ _ ω.nonneg
      _ ≤ ∑ p ∈ M.offDiag, Real.log (2 * Hn) / ω.Λ := Finset.sum_le_sum h_lift_preserves_pair
      _ = (M.offDiag.card : ℝ) * (Real.log (2 * Hn) / ω.Λ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N.card : ℝ) + 1) ^ 2 * (Real.log (2 * Hn) / ω.Λ) := mul_le_mul_of_nonneg_right hcard hL
      _ = ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ := by ring

end additive_combinatorics_sieve
