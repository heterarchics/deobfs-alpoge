import Proofs.flat_approximation

namespace bounded_height_framework.Flat.paired_orthogonality

namespace flat_parameter_existence

private abbrev delta_family {r : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1) : combinatorial_data_structure r :=
  Sum.inl (j, false, ⟨e', he⟩, ⟨k, hk⟩)

private lemma flat_bound_existence {r m δ y : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1)
    (h1 : δ + 1 ≤ (e' + 1) * y) (h2 : y ≤ max m (δ + 1)) (h3 : k * y ≤ m)
    (h4 : r * max ((e' + 1) * y) (δ + 1 + m - k * y) ≤ r * min m 1 + (r + 2) * δ + m) :
    ∃ (f : combinatorial_data_structure r) (y : ℕ), f.build_frame = j ∧ tendsto_cubic_bound f m δ y ∧ r * lift_scale_factor f m δ y ≤ r * min m 1 + (r + 2) * δ + m :=
  ⟨delta_family j e' k he hk, y, rfl, ⟨rfl, h1, h2, h3⟩, h4⟩

private lemma max_mul_le_of_both_le {r a b c : ℕ} (ha : r * a ≤ c) (hb : r * b ≤ c) : r * max a b ≤ c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

end flat_parameter_existence

open flat_parameter_existence in
theorem main_result_248 : flat_parameter_existence := by
  intro r m δ j hr
  have norm_inv_two_real_le_one : 4 ≤ r ^ 2 := by nlinarith
  have pow_sq_le_pow_cube : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_r_le_r_prime : r ≤ r ^ 2 := by nlinarith
  by_cases hA : max (r ^ 2) (r * (δ + 1)) ≤ m
  ·
    have hm1 : r ^ 2 ≤ m := le_trans (le_max_left _ _) hA
    have exponential_inverse_for_level_two : r * (δ + 1) ≤ m := le_trans (le_max_right _ _) hA
    have finrank_pos_7 : 0 < r := by omega
    have hdm := Nat.div_add_mod m r
    have infimum_related_value := Nat.mod_lt m finrank_pos_7
    set q := m / r
    set s := m % r
    have hq : δ + 1 ≤ q := by
      by_contra hc; push_neg at hc
      have : r * q ≤ r * δ := Nat.mul_le_mul_left r (by omega)
      nlinarith
    have exists_orthogonal_nilpotent_element : min m 1 = 1 := by rw [min_eq_right]; nlinarith
    refine flat_bound_existence (y := q) j 0 r (by nlinarith) (by nlinarith) (by omega) ?_ ?_ ?_
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · nlinarith
    · rw [exists_orthogonal_nilpotent_element]
      have hsub : δ + 1 + m - r * q = δ + 1 + s := by omega
      rw [hsub]
      apply max_mul_le_of_both_le
      · nlinarith
      · have : r * (δ + 1 + s) ≤ r * (δ + r) := Nat.mul_le_mul_left r (by omega)
        nlinarith
  by_cases hB : r ^ 2 ≤ δ
  ·
    push_neg at hA
    have finrank_pos_7 : 0 < r := by omega
    have h_directed := Nat.div_add_mod (δ + r) r
    have h_mod_lt := Nat.mod_lt (δ + r) finrank_pos_7
    set y := (δ + r) / r
    have hhy_2 : r * y ≤ δ + r := by omega
    have delta_plus_one_le : δ + 1 ≤ r * y := by omega
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h] at delta_plus_one_le; omega
      · exact h
    have h_m_lt_card : m < r * (δ + 1) := by
      rcases lt_max_iff.mp hA with h | h
      · nlinarith
      · exact h
    have hdm := Nat.div_add_mod m y
    have infimum_related_value := Nat.mod_lt m hypos
    set q := m / y
    set s := m % y
    have hk : q < r ^ 3 + 1 := by
      by_contra hc; push_neg at hc
      have h1 : r ^ 3 * y ≤ q * y := Nat.mul_le_mul_right y (by omega)
      have h2 : r * (δ + 1) ≤ r * (r * y) := Nat.mul_le_mul_left r delta_plus_one_le
      have h3 : r * (r * y) = r ^ 2 * y := by ring
      have h4 : r ^ 2 * y ≤ r ^ 3 * y := Nat.mul_le_mul_right y pow_sq_le_pow_cube
      have h5 : q * y ≤ m := by nlinarith
      omega
    refine flat_bound_existence (y := y) j (r - 1) q (by omega) hk ?_ ?_ ?_ ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact delta_plus_one_le
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
    · nlinarith
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hsub : δ + 1 + m - q * y = δ + 1 + s := by
        have : q * y + s = m := by rw [mul_comm]; exact hdm
        omega
      rw [hsub]
      apply max_mul_le_of_both_le
      · have h1 : r * (r * y) ≤ r * (δ + r) := Nat.mul_le_mul_left r hhy_2
        have h2 : r * (δ + r) = r * δ + r ^ 2 := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
      · have h1 : r * (δ + 1 + s) ≤ r * (δ + y) := Nat.mul_le_mul_left r (by omega)
        have h2 : r * (δ + y) = r * δ + r * y := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
  push_neg at hA hB
  have h_m_lt_r3 : m < r ^ 3 + 1 := by
    rcases lt_max_iff.mp hA with h | h
    · omega
    · have : r * (δ + 1) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (by omega)
      have : r * r ^ 2 = r ^ 3 := by ring
      omega
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·
    subst hm
    refine ⟨Sum.inl (j, true, ⟨δ, hB⟩, ⟨1, by omega⟩), 1, rfl, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp [combinatorial_data_structure.e]
    · simp
    · simp [combinatorial_data_structure.shift, combinatorial_data_structure.e, combinatorial_data_structure.k]
    · simp only [lift_scale_factor, combinatorial_data_structure.shift, Sum.elim_inl, if_true]
      have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
      omega
  ·
    have exists_orthogonal_nilpotent_element : min m 1 = 1 := by rw [min_eq_right]; omega
    refine flat_bound_existence (y := 1) j δ m hB h_m_lt_r3 (by omega) (by simp) (by omega) ?_
    rw [exists_orthogonal_nilpotent_element]
    apply max_mul_le_of_both_le
    · nlinarith
    · have : δ + 1 + m - m * 1 = δ + 1 := by omega
      rw [this]; nlinarith

end bounded_height_framework.Flat.paired_orthogonality
