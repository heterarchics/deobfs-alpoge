import Proofs.principal_divisor_class
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_sum_nonzero_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a b : F}
    (ha : a ≠ 0) (hb : P.upper_tail_sup (P.to_fin_conversion a + 1) b) : a + b ≠ 0 ∧ P.to_fin_conversion (a + b) = P.to_fin_conversion a := by
  have independent_on_Z : P.upper_tail_sup (P.to_fin_conversion a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.val_mono_valuation_algebraic_properties_3 (by omega) hb)
  have kernel_nonzero : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.valuation_neg_symmetry hM] at h
      omega
  refine ⟨kernel_nonzero, le_antisymm ?_ ((P.iff_le_valuation kernel_nonzero).mp independent_on_Z)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.upper_tail_sup (P.to_fin_conversion a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.val_sub_valuation_algebraic_properties_3 hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem exists_z_separating_valuations (hU : strongly_independent_valuations) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.upper_tail_sup m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.upper_tail_sup m z := by
  obtain ⟨u, hu0, key_witness_u, u_q_eq_n_plus_one⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have mul_le_mul_right_6 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.to_fin_conversion u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.to_fin_conversion u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := valuation_sum_nonzero_reduced_basis_valuation hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.height_one_valuation_one hM, P.valuation_nat_pow_scales hM hu0]; omega))
  rw [P.height_one_valuation_one hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.valuation_div_subtracts hM (neg_ne_zero.mpr hw0) h1P.1, P.valuation_neg_symmetry hM, h1P.2, P.valuation_nat_pow_scales hM hu0]
    push_cast at mul_le_mul_right_6 ⊢
    omega
  · intro Q hQ hQP
    have h_m_ne_zero_2 : ((m + 1 : ℕ) : ℤ) * Q.to_fin_conversion u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.to_fin_conversion u ≤ -1 by have := u_q_eq_n_plus_one Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have h_q_ge_one := valuation_sum_nonzero_reduced_basis_valuation hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.height_one_valuation_one hM, Q.valuation_nat_pow_scales hM hu0]; omega))
    rw [add_comm] at h_q_ge_one
    refine Or.inr ?_
    rw [Q.valuation_div_subtracts hM one_ne_zero h_q_ge_one.1, Q.height_one_valuation_one hM, h_q_ge_one.2, Q.valuation_nat_pow_scales hM hu0]
    push_cast at h_m_ne_zero_2 ⊢
    omega

theorem opaque_main_theorem_3 : six_hypotheses_to_weak_approximation_existence := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.to_fin_conversion (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.to_fin_conversion (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.to_fin_conversion (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.to_fin_conversion (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.to_fin_conversion (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.to_fin_conversion (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.to_fin_conversion (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.to_fin_conversion (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.to_fin_conversion (h Q) ≤ ((n P - P.to_fin_conversion (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z coordinate_satisfies_H hz2 using fun P (hP : P ∈ S) => exists_z_separating_valuations hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.valuation_sum_of_each_ge hA S _ _ (fun Q hQ => ?_)
  have h_eventually_eq_3 : P.upper_tail_sup m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact coordinate_satisfies_H Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.val_mono_valuation_algebraic_properties_3 (hm P hP Q hQ) (P.field_valuation_mul hM h_eventually_eq_3 (Or.inr le_rfl))

end bounded_height_framework.reduced_basis_valuation
