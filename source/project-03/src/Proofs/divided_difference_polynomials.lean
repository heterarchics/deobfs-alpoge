module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Polynomial

variable {F : Type} [Field F]

private noncomputable def shift_difference_polynomial (b a : F) (P : F[X]) : F[X] :=
  C b * P.comp (X + C 1) - C a * P

private theorem shift_difference_wronskian_identity {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (a : F)
    (k : ℕ) :
    weighted_polynomial_eval_sum α (fun i => shift_difference_polynomial (α i) a (P i)) k =
      weighted_polynomial_eval_sum α P (k + 1) - a * weighted_polynomial_eval_sum α P k := by
  unfold weighted_polynomial_eval_sum shift_difference_polynomial
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

private theorem divided_difference_natDegree_le (b a : F) (P : F[X]) :
    (shift_difference_polynomial b a P).natDegree ≤ P.natDegree := by
  unfold shift_difference_polynomial
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    (natDegree_C_mul_le _ _))
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private theorem comp_shift_leading_coeff (P : F[X]) :
    (P.comp (X + C 1)).coeff P.natDegree = P.leadingCoeff := by
  have h : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← h, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    leadingCoeff_X_add_C, one_pow, mul_one]

private theorem divided_difference_eq_zero_imp_poly_zero {b a : F} (hba : b ≠ a) {P : F[X]}
    (h : shift_difference_polynomial b a P = 0) : P = 0 := by
  have hc := congrArg (fun Q => Q.coeff P.natDegree) h
  simp only [shift_difference_polynomial, coeff_sub, coeff_C_mul, comp_shift_leading_coeff,
    coeff_natDegree, coeff_zero] at hc
  have : (b - a) * P.leadingCoeff = 0 := by rw [sub_mul]; exact hc
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hba
  · exact leadingCoeff_eq_zero.mp h1

private theorem divided_difference_const_zero (a : F) {P : F[X]}
    (hP : P.natDegree = 0) : shift_difference_polynomial a a P = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP]
  simp [shift_difference_polynomial]

private theorem divided_difference_coincident_degree_drop (a : F) {P : F[X]} (hP : 0 < P.natDegree) :
    (shift_difference_polynomial a a P).natDegree < P.natDegree := by
  have total_coeff_degree : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hR : P.comp (X + C 1) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at total_coeff_degree
    omega
  have hlt : (P.comp (X + C 1) - P).natDegree < P.natDegree := by
    by_cases h0 : P.comp (X + C 1) - P = 0
    · rw [h0, natDegree_zero]
      exact hP
    · refine natDegree_lt_natDegree h0 ?_
      have hd : (P.comp (X + C 1)).degree = P.degree := by
        rw [degree_eq_natDegree hR, degree_eq_natDegree (ne_zero_of_natDegree_gt hP), total_coeff_degree]
      have hl : (P.comp (X + C 1)).leadingCoeff = P.leadingCoeff := by
        rw [leadingCoeff, total_coeff_degree, comp_shift_leading_coeff]
      exact hd ▸ degree_sub_lt_left hd hR hl
  have : shift_difference_polynomial a a P = C a * (P.comp (X + C 1) - P) := by
    unfold shift_difference_polynomial
    ring
  rw [this]
  exact (natDegree_C_mul_le _ _).trans_lt hlt

private theorem shift_fixed_point_constant [CharZero F] {P : F[X]}
    (h : P.comp (X + C 1) = P) : P.natDegree = 0 := by
  have complex_sign_to_zmod2 : ∀ k : ℕ, P.eval (k : F) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congrArg (eval (k : F)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at hk
      rw [Nat.cast_succ, hk, ih]
  have house_zero_eq_zero_house_function_and_theta_polynomials : P - C (P.eval 0) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := F))).mono ?_)
    rintro x ⟨k, rfl⟩
    simp [complex_sign_to_zmod2 k]
  rw [sub_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials, natDegree_C]

private theorem vanishing_sum_polynomials [CharZero F] (N : ℕ) :
    ∀ (n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
      Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
      (∀ k < N, weighted_polynomial_eval_sum α P k = 0) → ∀ i, P i = 0 := by
  induction N with
  | zero =>
    intro n α P _ _ hsum _ i
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ N ih =>
    intro n α P hα hα0 hsum h_homogeneous_in_set
    rcases n with _ | m
    · exact fun i => i.elim0
    set a := α (Fin.last m) with ha
    set Q : Fin (m + 1) → F[X] := fun i => shift_difference_polynomial (α i) a (P i) with q_zero_eq
    have h_weighted_sum_zero : ∀ k < N, weighted_polynomial_eval_sum α Q k = 0 := by
      intro k hk
      rw [q_zero_eq, shift_difference_wronskian_identity, h_homogeneous_in_set (k + 1) (by omega), h_homogeneous_in_set k (by omega), mul_zero,
        sub_zero]
    have kernel_nonzero : ∀ i : Fin m, Q (Fin.castSucc i) = 0 → P (Fin.castSucc i) = 0 := by
      intro i hi
      refine divided_difference_eq_zero_imp_poly_zero (fun h => ?_) hi
      exact (Fin.castSucc_lt_last i).ne (hα h)
    rw [Fin.sum_univ_castSucc] at hsum
    by_cases hd : (P (Fin.last m)).natDegree = 0
    · have h_q_last_zero : Q (Fin.last m) = 0 := divided_difference_const_zero a hd
      have hsum' : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤ N := by
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (divided_difference_natDegree_le _ _ _) 1
        omega
      have witt_vector_prop : ∀ k < N, weighted_polynomial_eval_sum (α ∘ Fin.castSucc) (Q ∘ Fin.castSucc) k = 0 := by
        intro k hk
        rw [← h_weighted_sum_zero k hk]
        simp only [weighted_polynomial_eval_sum, Function.comp_apply]
        rw [Fin.sum_univ_castSucc (n := m), h_q_last_zero, eval_zero, zero_mul, add_zero]
      have hcs : ∀ i : Fin m, P (Fin.castSucc i) = 0 := fun i =>
        kernel_nonzero i (ih m _ _ (hα.comp (Fin.castSucc_injective m)) (fun i => hα0 _) hsum' witt_vector_prop i)
      have h0 := h_homogeneous_in_set 0 (Nat.succ_pos N)
      simp only [weighted_polynomial_eval_sum] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [hcs, eval_zero, Finset.sum_const_zero, zero_add, pow_zero,
        mul_one, Nat.cast_zero] at h0
      have hlast : P (Fin.last m) = 0 := by
        rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, h0, map_zero]
      intro i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hcs i
    · exfalso
      have h_sum_zero : ∑ i, ((Q i).natDegree + 1) ≤ N := by
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (divided_difference_natDegree_le _ _ _) 1
        have h2 : (Q (Fin.last m)).natDegree < (P (Fin.last m)).natDegree :=
          divided_difference_coincident_degree_drop a (Nat.pos_of_ne_zero hd)
        omega
      have h_log_height_nonneg_2 := ih (m + 1) α Q hα hα0 h_sum_zero h_weighted_sum_zero (Fin.last m)
      have hfix : (P (Fin.last m)).comp (X + C 1) = P (Fin.last m) := by
        have : C a * ((P (Fin.last m)).comp (X + C 1) - P (Fin.last m)) = 0 := by
          rw [← h_log_height_nonneg_2, q_zero_eq]
          simp only [shift_difference_polynomial]
          ring
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (C_eq_zero.mp h1) (hα0 _)
        · exact sub_eq_zero.mp h1
      exact hd (shift_fixed_point_constant hfix)

theorem polynomial_vandermonde_uniqueness_instance : polynomial_vandermonde_uniqueness := by
  intro F _ _ N n α P hα hα0 hsum h_homogeneous_in_set
  exact vanishing_sum_polynomials N n α P hα hα0 hsum h_homogeneous_in_set

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
