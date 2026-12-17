import Proofs.bounded_coeff_dependence

set_option autoImplicit false

open MvPolynomial

namespace derivation_frame_existence.primcodable_structure
namespace small_height_null_vector

variable {ι L : Type} [Fintype ι] [Field L]

theorem aeval_vmap_eq_sum_prod {b : ℕ} (y : ι → L) (a : (Fin b → Option ι) → ℤ) :
    aeval y (over_implies a) = ∑ u, (a u : L) * ∏ j, (u j).elim 1 y := by
  unfold over_implies
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_prod, aeval_C, eq_intCast]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases u j <;> simp

theorem absval_prod_elim_le_one {b : ℕ} (w : AbsoluteValue L ℝ) (y : ι → L) (hy : ∀ i, w (y i) ≤ 1) (u : Fin b → Option ι) :
    w (∏ j, (u j).elim 1 y) ≤ 1 := by
  refine Finset.prod_induction _ (fun x => w x ≤ 1)
    (fun _ _ ha hb => by rw [map_mul]; exact mul_le_one₀ ha (w.nonneg _) hb) (by simp) fun j _ => ?_
  cases u j with
  | none => simp
  | some i => exact hy i

theorem absval_nat_le_self (w : AbsoluteValue L ℝ) (n : ℕ) : w (n : L) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (by rw [map_one]; linarith)

theorem norm_embedding_le_one (w : AbsoluteValue L ℝ) (a : ℤ) : w (a : L) = w (a.natAbs : L) := by
  rcases Int.natAbs_eq a with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, w.map_neg]

theorem nonarchimedean_nat_le_one_nonarchimedean_absval_properties {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (n : ℕ) : w (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (hw _ _).trans (max_le ih (by rw [map_one]))

theorem nonarchimedean_sum_le_nonarchimedean_absval_properties {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α) (f : α → L) {t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ a, w (f a) ≤ t) : w (∑ a ∈ s, f a) ≤ t :=
  Finset.sum_induction f (fun x => w x ≤ t) (fun _ _ ha hb => (hw _ _).trans (max_le ha hb))
    (by simpa using ht) fun a _ => hf a

theorem nonarchimedean_sum_lt_nonarchimedean_absval_properties {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α) (f : α → L) {t : ℝ}
    (ht : 0 < t) (hf : ∀ a, w (f a) < t) : w (∑ a ∈ s, f a) < t :=
  Finset.sum_induction f (fun x => w x < t) (fun _ _ ha hb => (hw _ _).trans_lt (max_lt ha hb))
    (by simpa using ht) fun a _ => hf a

theorem nonarchimedean_val_le_one {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {b : ℕ} {y : ι → L} (hy : ∀ i, w (y i) ≤ 1)
    {t : L} (ht : Val b y t) : w t ≤ 1 := by
  obtain ⟨P, ⟨a, -, rfl⟩, rfl⟩ := ht
  rw [aeval_vmap_eq_sum_prod]
  refine nonarchimedean_sum_le_nonarchimedean_absval_properties hw _ _ zero_le_one fun u => ?_
  rw [map_mul, norm_embedding_le_one]
  exact mul_le_one₀ (nonarchimedean_nat_le_one_nonarchimedean_absval_properties hw _) (w.nonneg _) (absval_prod_elim_le_one w y hy u)

theorem valuation_span_power_bound_generic_point_valuation (w : AbsoluteValue L ℝ) {b : ℕ} {y : ι → L} (hy : ∀ i, w (y i) ≤ 1)
    {t : L} (ht : Val b y t) : w t ≤ b * (Fintype.card ι + 1) ^ b := by
  classical
  obtain ⟨P, ⟨a, ha, rfl⟩, rfl⟩ := ht
  rw [aeval_vmap_eq_sum_prod]
  refine (w.sum_le _ _).trans ?_
  have h1 : ∀ u ∈ (Finset.univ : Finset (Fin b → Option ι)), w ((a u : L) * ∏ j, (u j).elim 1 y) ≤ (b : ℝ) := by
    intro u _
    rw [map_mul, norm_embedding_le_one]
    have h2 : w ((a u).natAbs : L) ≤ (b : ℝ) := (absval_nat_le_self w _).trans (by exact_mod_cast ha u)
    exact (mul_le_of_le_one_right (w.nonneg _) (absval_prod_elim_le_one w y hy u)).trans h2
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {κ : Type} {b c : ℕ} {y : ι → L} {h h' : Fin c → κ → L} {w : AbsoluteValue L ℝ}

theorem sum_elim_abs_le_one (hy : ∀ i, w (y i) ≤ 1) {s s' : Fin c → L} (hs : ∀ j, w (s j) ≤ 1) (hs' : ∀ j, w (s' j) ≤ 1) :
    ∀ i, w (Sum.elim y (Sum.elim s s') i) ≤ 1 := by
  rintro (i | j | j)
  · exact hy i
  · exact hs j
  · exact hs' j

theorem nonarchimedean_factorial_bound [CharZero L] (hc : auxiliary_structure_for_height_bound b y h h') (hy : ∀ i, w (y i) ≤ 1) (hw : IsNonarchimedean w) :
    ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k) := by
  by_contra hn
  have hn' : ∀ j, ∃ k, w (h' j k) ≤ 1 ∧ w (h j k) < w (b.factorial : L) := fun j => by
    by_contra h2
    exact hn ⟨j, fun k hk => not_lt.1 fun h3 => h2 ⟨k, hk, h3⟩⟩
  choose k from_membership transfer_prop_a using hn'
  obtain ⟨N, h_sc_reaches, hN, Q, hQ, hsum⟩ := hc k
  have hpos : 0 < w (b.factorial : L) := w.pos (Nat.cast_ne_zero.2 b.factorial_ne_zero)
  have hz := sum_elim_abs_le_one hy (s := fun j => h j (k j)) (s' := fun j => h' j (k j))
    (fun j => (transfer_prop_a j).le.trans (nonarchimedean_nat_le_one_nonarchimedean_absval_properties hw _)) from_membership
  have h1 : w (N : L) < w (b.factorial : L) := by
    rw [hsum]
    refine nonarchimedean_sum_lt_nonarchimedean_absval_properties hw _ _ hpos fun j => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.nonneg _) (nonarchimedean_val_le_one hw hz (hQ j))).trans_lt (transfer_prop_a j)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hN h_sc_reaches
  have h2 : w (b.factorial : L) ≤ w (N : L) := by
    rw [hm, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.nonneg _) (nonarchimedean_nat_le_one_nonarchimedean_absval_properties hw _)
  exact absurd h1 (not_lt.2 h2)

theorem archimedean_polynomial_bound (hc : auxiliary_structure_for_height_bound b y h h') (hy : ∀ i, w (y i) ≤ 1) (hw : ∀ N : ℕ, 0 < N → 1 ≤ w N) :
    ∃ j, ∀ k, w (h' j k) ≤ 1 → 1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k) := by
  by_contra hn
  have hn' : ∀ j, ∃ k, w (h' j k) ≤ 1 ∧
      ((c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) : ℝ) * w (h j k) < 1 := fun j => by
    by_contra h2
    exact hn ⟨j, fun k hk => not_lt.1 fun h3 => h2 ⟨k, hk, h3⟩⟩
  choose k from_membership transfer_prop_a using hn'
  obtain ⟨N, -, hN, Q, hQ, hsum⟩ := hc k
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = b * (Fintype.card ι + 2 * c + 1) ^ b := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hM : ((c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) : ℝ) = c * B + 1 := by
    rw [hB]; push_cast; ring
  have hc0 : (0 : ℝ) ≤ c * B := mul_nonneg (Nat.cast_nonneg c) hB0
  simp only [hM] at transfer_prop_a
  have hz := sum_elim_abs_le_one hy (s := fun j => h j (k j)) (s' := fun j => h' j (k j))
    (fun j => by
      have h3 := transfer_prop_a j
      have h4 := mul_nonneg hc0 (w.nonneg (h j (k j)))
      show w (h j (k j)) ≤ 1
      nlinarith) from_membership
  have q_diagonal_mul_b : ∀ j, w (Q j) ≤ B := fun j => by
    refine (valuation_span_power_bound_generic_point_valuation w hz (hQ j)).trans (le_of_eq ?_)
    rw [hB, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have h1 : (c * B + 1) * w (N : L) ≤ c * B := by
    rw [hsum]
    refine (mul_le_mul_of_nonneg_left (w.sum_le _ _) (by linarith)).trans ?_
    rw [Finset.mul_sum]
    have h5 : ∀ j ∈ (Finset.univ : Finset (Fin c)), (c * B + 1) * w (h j (k j) * Q j) ≤ B := by
      intro j _
      rw [map_mul, ← mul_assoc]
      exact (mul_le_of_le_one_left (w.nonneg _) (transfer_prop_a j).le).trans (q_diagonal_mul_b j)
    refine (Finset.sum_le_card_nsmul _ _ _ h5).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := hw N hN
  nlinarith

theorem sound (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
    (w : AbsoluteValue L ℝ) (hc : auxiliary_structure_for_height_bound b y h h') (hy : ∀ i, w (y i) ≤ 1) :
    (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k)) :=
  ⟨nonarchimedean_factorial_bound hc hy, archimedean_polynomial_bound hc hy⟩

end small_height_null_vector
end derivation_frame_existence.primcodable_structure
