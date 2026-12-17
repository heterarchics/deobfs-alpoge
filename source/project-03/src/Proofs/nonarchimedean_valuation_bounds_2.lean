module
public import Proofs.nonarchimedean_height_roots

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

open Finset

private theorem nonarchimedean_sum_bound_field_jacobian_criterion_main_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem nonarch_absval_sum_zero_max_attained_twice {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have mem_adjoin_inverse_eval : w (t N) ≤ w (t m) := hmax N (by simp)
  have m_pos_x : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) mem_adjoin_inverse_eval
  have hm0 : t m ≠ 0 := fun h => by simp [h] at m_pos_x
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      nonarchimedean_sum_bound_field_jacobian_criterion_main_3 hna _ t m_pos_x fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have h_prod_bound_2 : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [h_prod_bound_2, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, final_assembly_result⟩ := key
  have k_ne_m : k ≠ m := ne_of_mem_erase hk
  have transition_bound : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have transition_matrix_existence : t k ≠ 0 := fun h => by simp [h] at final_assembly_result; linarith
  rcases lt_or_gt_of_ne k_ne_m with h | h
  · exact ⟨k, m, h, hmN, transition_matrix_existence, hm0, final_assembly_result⟩
  · exact ⟨m, k, h, transition_bound, hm0, transition_matrix_existence, final_assembly_result.symm⟩

private theorem denominator_coprime_to_prime_under_division {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den) (boolean_component_weight : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) = Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact boolean_component_weight h
  · exact hn h

theorem nonarchimedean_valuation_rational_exponent : nonarch_valuation_rational_exponent := by
  intro L _ w q N c e y hq h_log_le_transfer hna hy pow_le_house_pow hsum complex_sign_to_zmod2
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, h_b_le_n, ha0, corollary_Q, heq⟩ :=
    nonarch_absval_sum_zero_max_attained_twice hna N (fun k => c k * y ^ k) (mul_ne_zero pow_le_house_pow (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul corollary_Q
  obtain ⟨hda, hwa⟩ := complex_sign_to_zmod2 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := complex_sign_to_zmod2 (a + n + 1) h_b_le_n hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denominator_coprime_to_prime_under_division hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have house_pow_le_pow_house : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a = ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), house_pow_le_pow_house,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
