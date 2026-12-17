import Mathlib
import Background.differential_ideal_closure
import Background.weighted_sum_ideal_sheaf

namespace ideal_sheaf_smooth_resolution

theorem sub_distributive_ideal_sheaf_smooth_resolution (m : ℕ) (c c' : ℕ → ℕ) (h : ∀ j, c' j ≤ c j) :
    weighted_sum_ideal_sheaf_smooth_resolution m (fun j => c j - c' j) = weighted_sum_ideal_sheaf_smooth_resolution m c - weighted_sum_ideal_sheaf_smooth_resolution m c' := by
  have h2 : (fun j => (c j - c' j) + c' j) = c := funext fun j => Nat.sub_add_cancel (h j)
  have key : weighted_sum_ideal_sheaf_smooth_resolution m (fun j => c j - c' j) + weighted_sum_ideal_sheaf_smooth_resolution m c' = weighted_sum_ideal_sheaf_smooth_resolution m c := by
    rw [← weighted_sum_add_pointwise m (fun j => c j - c' j) c', h2]
  omega

private theorem single_point_value (m j q : ℕ) (hj : j ∈ Finset.range m) :
    weighted_sum_ideal_sheaf_smooth_resolution m (fun i => if i = j then q else 0) = (m - j) * q := by
  simp only [weighted_sum_unfold]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hcon
    exact absurd hj hcon

theorem exact_multiple_existence (m L r : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (c : ℕ → ℕ)
    (hc : r * L + (m - 1) * L ≤ weighted_sum_ideal_sheaf_smooth_resolution m c) :
    ∃ c' : ℕ → ℕ, (∀ j, c' j ≤ c j) ∧ weighted_sum_ideal_sheaf_smooth_resolution m c' = r * L := by
  induction r generalizing c with
  | zero =>
      refine ⟨fun _ => 0, fun i => Nat.zero_le _, ?_⟩
      simp [weighted_sum_unfold]
  | succ r ih =>
      have w_pos_4 : 0 < weighted_sum_ideal_sheaf_smooth_resolution m c :=
        lt_of_lt_of_le (mul_pos (Nat.succ_pos r) hL) (le_trans (Nat.le_add_right _ _) hc)
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0] at w_pos_4
          simp [weighted_sum_unfold] at w_pos_4
        · exact h0
      have h_valuation_bound_5 : ∀ a b : ℕ, a < b → a ≤ b - 1 := by
        intro a b h
        omega
      have hex : ∃ j ∈ Finset.range m, L ≤ (m - j) * c j := by
        by_contra hcon
        push Not at hcon
        have h1 : weighted_sum_ideal_sheaf_smooth_resolution m c ≤ ∑ _x ∈ Finset.range m, (L - 1) := by
          rw [weighted_sum_unfold]
          refine Finset.sum_le_sum ?_
          intro i hi
          exact h_valuation_bound_5 _ _ (hcon i hi)
        have h2 : ∑ _x ∈ Finset.range m, (L - 1) = m * (L - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [h2] at h1
        have hA : m * (L - 1) + m = m * L := by
          have h' : L - 1 + 1 = L := Nat.sub_add_cancel hL
          calc m * (L - 1) + m = m * (L - 1 + 1) := by ring
            _ = m * L := by rw [h']
        have hB : (m - 1) * L + L = m * L := by
          have h' : m - 1 + 1 = m := Nat.sub_add_cancel hm
          calc (m - 1) * L + L = (m - 1 + 1) * L := by ring
            _ = m * L := by rw [h']
        have hC : L ≤ (r + 1) * L := by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (r + 1) * L := Nat.mul_le_mul (by omega) (le_refl L)
        have key : ∀ X Y Z W mm full_commutation_relation_product : ℕ,
            X + Y ≤ Z → Z + mm = W → Y + full_commutation_relation_product = W → full_commutation_relation_product ≤ X → 1 ≤ mm → False := by
          intro X Y Z W mm full_commutation_relation_product ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv
          omega
        exact key ((r + 1) * L) ((m - 1) * L) (m * (L - 1)) (m * L) m L
          (le_trans hc h1) hA hB hC hm
      obtain ⟨j, j_property, h_s_lt_j_plus_l⟩ := hex
      have hjm : j < m := Finset.mem_range.mp j_property
      have hw0 : 0 < m - j := Nat.sub_pos_of_lt hjm
      have hw1 : 1 ≤ m - j := hw0
      obtain ⟨q, hq⟩ := hdvd (m - j) hw1 (Nat.sub_le m j)
      have hqc : q ≤ c j := by
        refine Nat.le_of_mul_le_mul_left ?_ hw0
        rw [← hq]
        exact h_s_lt_j_plus_l
      have w_u_le_one : ∀ i, (if i = j then q else 0) ≤ c i := by
        intro i
        by_cases hij : i = j
        · rw [if_pos hij, hij]
          exact hqc
        · rw [if_neg hij]
          exact Nat.zero_le _
      have hu : weighted_sum_ideal_sheaf_smooth_resolution m (fun i => if i = j then q else 0) = L := by
        rw [single_point_value m j q j_property]
        exact hq.symm
      have hd : weighted_sum_ideal_sheaf_smooth_resolution m (fun i => c i - (if i = j then q else 0)) = weighted_sum_ideal_sheaf_smooth_resolution m c - L := by
        have h := sub_distributive_ideal_sheaf_smooth_resolution m c (fun i => if i = j then q else 0) w_u_le_one
        rw [hu] at h
        exact h
      have norm_inv_two_complex_le_one : r * L + L + (m - 1) * L ≤ weighted_sum_ideal_sheaf_smooth_resolution m c := by
        calc r * L + L + (m - 1) * L = (r + 1) * L + (m - 1) * L := by ring
          _ ≤ weighted_sum_ideal_sheaf_smooth_resolution m c := hc
      have hc' : r * L + (m - 1) * L
          ≤ weighted_sum_ideal_sheaf_smooth_resolution m (fun i => c i - (if i = j then q else 0)) := by
        rw [hd]
        have h_sub_ne_zero : ∀ A B C W : ℕ, A + C + B ≤ W → A + B ≤ W - C := by
          intro A B C W h
          omega
        exact h_sub_ne_zero _ _ _ _ norm_inv_two_complex_le_one
      obtain ⟨e, he1, e2_intertwining⟩ := ih (fun i => c i - (if i = j then q else 0)) hc'
      refine ⟨fun i => e i + (if i = j then q else 0), ?_, ?_⟩
      · intro i
        have h1 : e i ≤ c i - (if i = j then q else 0) := he1 i
        have h2 : (if i = j then q else 0) ≤ c i := w_u_le_one i
        show e i + (if i = j then q else 0) ≤ c i
        by_cases hij : i = j
        · rw [if_pos hij] at h1 h2 ⊢
          omega
        · rw [if_neg hij] at h1 h2 ⊢
          omega
      · have hsplit : weighted_sum_ideal_sheaf_smooth_resolution m (fun i => e i + (if i = j then q else 0))
            = weighted_sum_ideal_sheaf_smooth_resolution m e + weighted_sum_ideal_sheaf_smooth_resolution m (fun i => if i = j then q else 0) :=
          weighted_sum_add_pointwise m e (fun i => if i = j then q else 0)
        rw [hsplit, e2_intertwining, hu]
        ring

section Balanced

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

theorem ideal_pow_le_mul_pow (J : Ideal S) (m a n : ℕ) :
    ideal_sup_weighted_product k J m a ^ n ≤ ideal_sup_weighted_product k J m (n * a) := by
  induction n with
  | zero => simp [ordinary_power_zero_is_top]
  | succ n ih =>
      calc ideal_sup_weighted_product k J m a ^ (n + 1)
          = ideal_sup_weighted_product k J m a ^ n * ideal_sup_weighted_product k J m a := pow_succ _ _
        _ ≤ ideal_sup_weighted_product k J m (n * a) * ideal_sup_weighted_product k J m a := Ideal.mul_mono ih le_rfl
        _ ≤ ideal_sup_weighted_product k J m (n * a + a) := ordinary_power_product_bound k J m _ _
        _ = ideal_sup_weighted_product k J m ((n + 1) * a) := by
            rw [(by ring : n * a + a = (n + 1) * a)]

theorem ideal_mul_additivity (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r t : ℕ) (ht : (m - 1) * L ≤ t) :
    ideal_sup_weighted_product k J m (r * L) * ideal_sup_weighted_product k J m t = ideal_sup_weighted_product k J m (r * L + t) := by
  refine le_antisymm (ordinary_power_product_bound k J m _ _) ?_
  rw [ordinary_power_le_iff]
  intro c hc
  have norm_inv_two_complex_le_one : r * L + (m - 1) * L ≤ weighted_sum_ideal_sheaf_smooth_resolution m c :=
    le_trans (Nat.add_le_add_left ht (r * L)) hc
  obtain ⟨c', h_ext_result, h_ratio_bound⟩ := exact_multiple_existence m L r hL hdvd c norm_inv_two_complex_le_one
  have h2 : (fun j => c' j + (c j - c' j)) = c := funext fun j => Nat.add_sub_cancel' (h_ext_result j)
  have hsplit : ideal_power_product k J m c' * ideal_power_product k J m (fun j => c j - c' j)
      = ideal_power_product k J m c := by
    rw [ideal_power_product_mul_add k J m c' (fun j => c j - c' j), h2]
  rw [← hsplit]
  refine Ideal.mul_mono ?_ ?_
  · exact indexed_ideal_le_ordinary_power k J m (r * L) c' (le_of_eq h_ratio_bound.symm)
  · refine indexed_ideal_le_ordinary_power k J m t _ ?_
    rw [sub_distributive_ideal_sheaf_smooth_resolution m c c' h_ext_result, h_ratio_bound]
    have h_sub_ne_zero : ∀ A B W : ℕ, A + B ≤ W → B ≤ W - A := by
      intro A B W h
      omega
    exact h_sub_ne_zero (r * L) t (weighted_sum_ideal_sheaf_smooth_resolution m c) hc

theorem ideal_pow_as_scaled_argument (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (j : ℕ) (hj : 1 ≤ j) :
    ideal_sup_weighted_product k J m (r * L) ^ j = ideal_sup_weighted_product k J m (j * (r * L)) := by
  induction j with
  | zero => exact absurd hj (by omega)
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · have hn1 : 1 ≤ n := hn
        have ihn := ih hn1
        have hmt : (m - 1) * L ≤ n * (r * L) := by
          calc (m - 1) * L ≤ r * L := Nat.mul_le_mul hr (le_refl L)
            _ = 1 * (r * L) := (one_mul _).symm
            _ ≤ n * (r * L) := Nat.mul_le_mul hn1 (le_refl (r * L))
        calc ideal_sup_weighted_product k J m (r * L) ^ (n + 1)
            = ideal_sup_weighted_product k J m (r * L) ^ n * ideal_sup_weighted_product k J m (r * L) := pow_succ _ _
          _ = ideal_sup_weighted_product k J m (n * (r * L)) * ideal_sup_weighted_product k J m (r * L) := by rw [ihn]
          _ = ideal_sup_weighted_product k J m (r * L) * ideal_sup_weighted_product k J m (n * (r * L)) := mul_comm _ _
          _ = ideal_sup_weighted_product k J m (r * L + n * (r * L)) :=
              ideal_mul_additivity k J m L hL hdvd r (n * (r * L)) hmt
          _ = ideal_sup_weighted_product k J m ((n + 1) * (r * L)) := by
              rw [(by ring : r * L + n * (r * L) = (n + 1) * (r * L))]

theorem ideal_binomial_coefficient_bound (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (i : ℕ) (hi : i < r * L) :
    jacobic_iterate k i (ideal_sup_weighted_product k J m (r * L)) ^ (r * L) ≤
      ideal_sup_weighted_product k J m (r * L) ^ (r * L - i) := by
  have hi' : 1 ≤ r * L - i := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hi)
  calc jacobic_iterate k i (ideal_sup_weighted_product k J m (r * L)) ^ (r * L)
      ≤ ideal_sup_weighted_product k J m (r * L - i) ^ (r * L) :=
        Ideal.pow_right_mono (frobenius_of_ordinary_power_bound k J m (r * L) i) (r * L)
    _ ≤ ideal_sup_weighted_product k J m (r * L * (r * L - i)) := ideal_pow_le_mul_pow k J m (r * L - i) (r * L)
    _ = ideal_sup_weighted_product k J m ((r * L - i) * (r * L)) := by
        rw [Nat.mul_comm (r * L) (r * L - i)]
    _ = ideal_sup_weighted_product k J m (r * L) ^ (r * L - i) :=
        (ideal_pow_as_scaled_argument k J m L hL hdvd r hr (r * L - i) hi').symm

end Balanced

end ideal_sheaf_smooth_resolution
