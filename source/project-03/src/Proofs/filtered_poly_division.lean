module
public import Proofs.polynomial_filtration_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.filtered_ring_structure_linear_recurrence_and_polynomial_bounds
open Polynomial
variable {T : Type*} [CommRing T] (Φ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T)

private theorem euclidean_division_in_filtered_submodule [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polynomial_filtration w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.polynomial_filtration w).F a b →
      ∃ q r : T[X], q ∈ (Φ.polynomial_filtration w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.polynomial_filtration w).F a b ∧
        r + D * q = N ∧ r.degree < D.degree := by
  induction n with
  | zero =>
    intro a b N hN hNF
    have h0 : N = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp hN
    subst h0
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by
      rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hm.ne_zero⟩
  | succ n ih =>
    intro a b N hN hNF
    by_cases hlt : N.degree < D.degree
    · exact ⟨0, N, zero_mem _, hNF, by simp, hlt⟩
    rw [not_lt] at hlt
    have valuation_bound_submodule_2 : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr valuation_bound_submodule_2
    have p_mem_prime : P ∈ (Φ.polynomial_filtration w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.polynomial_filtration w).mul_mem (Φ.constant_map_in_polynomial_filtration w ((Φ.polynomial_filtration_iff.1 hNF) N.natDegree))
        ((Φ.polynomial_filtration w).graded_algebra_pow (Φ.X_in_polynomial_filtration w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have h_product_bound_7 : P * D ∈ (Φ.polynomial_filtration w).F a b := by
      convert (Φ.polynomial_filtration w).mul_mem p_mem_prime hD using 2
      simp
    have total_coeff_degree : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree valuation_bound_submodule_2,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left total_coeff_degree.symm valuation_bound_submodule_2
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree valuation_bound_submodule_2] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF h_product_bound_7)
    refine ⟨q + P, r, add_mem hq p_mem_prime, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem mod_by_monic_stays_in_filtered_set {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polynomial_filtration w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.polynomial_filtration w).F a b) :
    N %ₘ D ∈ (Φ.polynomial_filtration w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have total_coeff_degree : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.euclidean_division_in_filtered_submodule hm hD (N.natDegree + 1) total_coeff_degree hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem quot_by_monic_shifts_filtration {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.polynomial_filtration w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.polynomial_filtration w).F a b) :
    N /ₘ D ∈ (Φ.polynomial_filtration w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have total_coeff_degree : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.euclidean_division_in_filtered_submodule hm hD (N.natDegree + 1) total_coeff_degree hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.filtered_ring_structure_linear_recurrence_and_polynomial_bounds
