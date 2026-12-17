module
public import Proofs.size_index_type_instances

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace diophantine_sieve_existence

theorem neg_mul_log_upper_bound_matrix_split_and_selection_3 {w m N : ℝ} (hw : 0 ≤ w) (h_wm_formula : w ≤ m) (hN : 0 < N) :
    Real.negMulLog w ≤ w * (Real.log N - Real.log m) + (m / N - w) := by
  rcases hw.eq_or_lt with rfl | hw0
  · simpa using div_nonneg h_wm_formula hN.le
  · have hm : 0 < m := hw0.trans_le h_wm_formula
    have key := Real.log_le_sub_one_of_pos (show 0 < m / (N * w) by positivity)
    rw [Real.log_div hm.ne' (by positivity), Real.log_mul hN.ne' hw0.ne'] at key
    have e : w * (m / (N * w) - 1) = m / N - w := by field_simp
    have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left key hw0.le
    rw [Real.negMulLog]
    nlinarith

theorem sum_neg_mul_log_bound {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤
      Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  calc ∑ i ∈ s, Real.negMulLog (w i)
      ≤ ∑ i ∈ s, (w i * (Real.log s.card - Real.log (∑ k ∈ s, w k)) + ((∑ k ∈ s, w k) / s.card - w i)) :=
        Finset.sum_le_sum fun i hi =>
          neg_mul_log_upper_bound_matrix_split_and_selection_3 (hw i) (Finset.single_le_sum (fun k _ => hw k) hi) hN
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul, Real.negMulLog]
        field_simp
        ring

def symmetric_convexity_bound {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

theorem eq_nonzero_count {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) :
    symmetric_convexity_bound v j = (Finset.univ.filter fun i => v j i ≠ 0).card := by
  rw [symmetric_convexity_bound, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all

theorem nonneg_matrix_split_and_selection {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}
    (h : doubly_stochastic_support v sh w) : 0 ≤ entropy_like_sum v w := by
  unfold entropy_like_sum
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  have hw0 := h.nonneg j i
  have hw1 : w j i ≤ 1 :=
    calc w j i ≤ ∑ k, w j k := Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)
      _ = 1 := h.row j
  refine add_nonneg ?_ (Real.negMulLog_nonneg hw0 hw1)
  by_cases boolean_component_weight : v j i = 0
  · simp [h.supp j i boolean_component_weight]
  · exact mul_nonneg hw0 (Real.log_nonneg (by exact_mod_cast Int.one_le_abs boolean_component_weight))

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

section pairing_data_structure
variable (h : doubly_stochastic_support (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem w_off_diag_inl_zero {j j' : ρ} (hj : j ≠ j') : w j (.inl j') = 0 :=
  h.supp j (.inl j') (by simp [Matrix.one_apply_ne hj])

theorem w_diag_inl_eq_u (j : ρ) : w j (.inl j) = u j := by
  have hc := h.col (.inl j)
  rw [Finset.sum_eq_single j (fun j' _ hj' => w_off_diag_inl_zero h hj') (by simp)] at hc
  simpa using hc

theorem sum_w_inr_eq_one_minus_u (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  have hr := h.row j
  rw [Fintype.sum_sum_type,
    Finset.sum_eq_single j (fun j' _ hj' => w_off_diag_inl_zero h (Ne.symm hj')) (by simp),
    w_diag_inl_eq_u h] at hr
  linarith

theorem fromCols_decomposition_matrix_split_and_selection : entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [← Finset.sum_add_distrib]
  unfold entropy_like_sum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type]
  have hl : ∑ j', (w j (.inl j') * Real.log |((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j (.inl j') : ℤ) : ℝ)| +
      Real.negMulLog (w j (.inl j'))) = Real.negMulLog (u j) := by
    rw [Finset.sum_eq_single j]
    · simp [w_diag_inl_eq_u h]
    · intro j' _ hj'
      simp [w_off_diag_inl_zero h (Ne.symm hj')]
    · simp
  rw [hl]
  simp only [Matrix.fromCols_apply_inr, Finset.sum_add_distrib]
  ring

theorem negMulLog_plus_sum_le_binEntropy_plus_log (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + symmetric_convexity_bound v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0 with hs
  have hu0 : 0 ≤ u j := w_diag_inl_eq_u h j ▸ h.nonneg j (.inl j)
  have hoff : ∀ i, i ∉ s → w j (.inr i) = 0 := fun i hi =>
    h.supp j (.inr i) (by simpa [hs] using hi)
  have h_p_divides : ∑ i, Real.negMulLog (w j (.inr i)) = ∑ i ∈ s, Real.negMulLog (w j (.inr i)) :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hoff i hi]).symm
  have top_val_eq : ∑ i ∈ s, w j (.inr i) = 1 - u j := by
    rw [← sum_w_inr_eq_one_minus_u h j]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi
  have hb := sum_neg_mul_log_bound s (fun i => w j (.inr i)) (fun i => h.nonneg j _)
  simp only [top_val_eq] at hb
  have hcard : s.card = symmetric_convexity_bound v j := (eq_nonzero_count v j).symm
  have h_last_bound_3 : 0 ≤ Real.log s.card := Real.log_natCast_nonneg _
  have l_ne_one : Real.log s.card ≤ Real.log (c + symmetric_convexity_bound v j : ℕ) := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (Nat.cast_le.mpr (by rw [hcard]; exact Nat.le_add_left _ _))
  have hm : (1 - u j) * Real.log s.card ≤ Real.log s.card := by nlinarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h_p_divides]
  linarith

theorem log_abs_v_sum_bound {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have hcol : ∀ i, ∑ j, w j (.inr i) = sh i := fun i => by simpa using h.col (.inr i)
  calc ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)|
      ≤ ∑ j, ∑ i, w j (.inr i) * (lam i - a j) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        by_cases boolean_component_weight : v j i = 0
        · simp [h.supp j (.inr i) (by simpa using boolean_component_weight)]
        · exact mul_le_mul_of_nonneg_left (hl j i boolean_component_weight) (h.nonneg j _)
    _ = ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
        simp only [← hcol, ← sum_w_inr_eq_one_minus_u h, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i j => lam i * w j (.inr i)), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem cost_function_bounded_above {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) (c : ρ → ℕ) :
    entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w ≤ ∑ i, lam i * sh i - ∑ j, a j +
      ∑ j, (a j * u j + Real.binEntropy (u j)) + ∑ j, Real.log (c j + symmetric_convexity_bound v j : ℕ) := by
  rw [fromCols_decomposition_matrix_split_and_selection h]
  have h1 := log_abs_v_sum_bound h hl
  have h2 : ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) ≤
      ∑ j, (Real.binEntropy (u j) + Real.log (c j + symmetric_convexity_bound v j : ℕ)) :=
    Finset.sum_le_sum fun j _ => negMulLog_plus_sum_le_binEntropy_plus_log h (c j) j
  have h3 : ∑ j, a j * (1 - u j) = ∑ j, a j - ∑ j, a j * u j := by
    simp [mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib] at h2 ⊢
  linarith

end pairing_data_structure

end diophantine_sieve_existence
end entropy_decomposition_determinant
