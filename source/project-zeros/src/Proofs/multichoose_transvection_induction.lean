module
public import Proofs.binomial_cone_transform

@[expose] public section

open scoped BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.multichoose_matrix_transvection
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def multichoose_matrix (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def multichOOSE_matrix_row_shifted (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then multichoose_matrix r x (m + 1) i l else multichoose_matrix r x m i l

private lemma multichOOSE_matrix_zero_is_identity (x : R) : multichoose_matrix r x 0 = 1 := by
  ext i l
  simp only [multichoose_matrix, Matrix.one_apply, Nat.zero_min]
  by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) ≤ l
  · rw [if_pos zero_set_degree_bound_degree_bounds_and_linear_dependence]
    rcases Nat.eq_or_lt_of_le zero_set_degree_bound_degree_bounds_and_linear_dependence with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have kernel_nonzero_2 : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg kernel_nonzero_2]
      simp
  · rw [if_neg zero_set_degree_bound_degree_bounds_and_linear_dependence]
    have kernel_nonzero_2 : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg kernel_nonzero_2]

private lemma transvection_product_equals_binomial_lower_triangular (x : R) : multichoose_matrix r x (r + 1) = binomial_lower_triangular_matrix r x := by
  ext i l
  simp only [multichoose_matrix, binomial_lower_triangular_matrix]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) ≤ l
  · rw [if_pos zero_set_degree_bound_degree_bounds_and_linear_dependence, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm zero_set_degree_bound_degree_bounds_and_linear_dependence]
  · rw [if_neg zero_set_degree_bound_degree_bounds_and_linear_dependence, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma at_r_equals (x : R) (m : ℕ) : multichOOSE_matrix_row_shifted r x m r = multichoose_matrix r x m := by
  ext i l
  simp only [multichOOSE_matrix_row_shifted]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [multichoose_matrix]
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [zero_set_degree_bound_degree_bounds_and_linear_dependence, hl]
    · simp [zero_set_degree_bound_degree_bounds_and_linear_dependence]
  · rfl

private lemma at_m_equals_succ (x : R) (m : ℕ) : multichOOSE_matrix_row_shifted r x m m = multichoose_matrix r x (m + 1) := by
  ext i l
  simp only [multichOOSE_matrix_row_shifted]
  split_ifs with h
  · rfl
  · simp only [multichoose_matrix]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma transvection_decomposition (x : R) (m : ℕ) (j : Fin r) (h_m_le_j : m ≤ (j : ℕ)) :
    multichOOSE_matrix_row_shifted r x m j = transvection j.castSucc j.succ x * multichOOSE_matrix_row_shifted r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [multichOOSE_matrix_row_shifted, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [multichoose_matrix, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have eval_rename_sum_inr_eq_aeval_map : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    by_cases hjl : (j : ℕ) ≤ l
    · rcases Nat.eq_or_lt_of_le hjl with h | h
      · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
        simp [← h]
      · have hn : (j : ℕ) + 1 ≤ l := by omega
        obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - j = k + 1 := ⟨(l : ℕ) - j - 1, by omega⟩
        have hk' : (l : ℕ) - ((j : ℕ) + 1) = k := by omega
        rw [if_pos hjl, if_pos hjl, if_pos hn, hk, hk', Nat.multichoose_succ_succ]
        push_cast
        ring
    · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
      simp [hjl, hn]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij]
    simp only [multichOOSE_matrix_row_shifted]
    have : ((j : ℕ) ≤ i) ↔ ((j : ℕ) + 1 ≤ i) := by
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (Fin.ext (by simp [h'])) hij
        · omega
      · intro h; omega
    by_cases h : (j : ℕ) + 1 ≤ i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem induction_by_transvections (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (homogeneous_component_preserved_under_move : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (binomial_lower_triangular_matrix r x) := by
  have h_multichoose_induction : ∀ m, m ≤ r → Q (multichoose_matrix r x m) → Q (multichoose_matrix r x (m + 1)) := by
    intro m h_m_le_n_3 hm
    have key : ∀ d, m + d ≤ r → Q (multichOOSE_matrix_row_shifted r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [at_r_equals] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have reduce_polynomial_identity_to_S := transvection_decomposition r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at reduce_polynomial_identity_to_S
        rw [e] at reduce_polynomial_identity_to_S
        rw [reduce_polynomial_identity_to_S]
        exact homogeneous_component_preserved_under_move _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, at_m_equals_succ] at this
  have cubic_diophantine_bound_for_helper_fn : ∀ m, m ≤ r + 1 → Q (multichoose_matrix r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [multichOOSE_matrix_zero_is_identity]; exact h1
    | succ m ih => intro hm; exact h_multichoose_induction m (by omega) (ih (by omega))
  rw [← transvection_product_equals_binomial_lower_triangular]
  exact cubic_diophantine_bound_for_helper_fn (r + 1) le_rfl

end spectral_character_approximation.cone_evaluation_bounds.multichoose_matrix_transvection
