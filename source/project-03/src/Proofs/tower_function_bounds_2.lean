module
public import Proofs.uniform_approximation_chain

@[expose] public section

namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open diophantine_approximation_height_bounds

theorem tower_step_recurrence (j x : ℕ) : sub_fin_succ (j + 1) x = 2 ^ sub_fin_succ j x := rfl

theorem f_h_monotone (j : ℕ) {x y : ℕ} (h : x ≤ y) : sub_fin_succ j x ≤ sub_fin_succ j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem iterate_increasing (j x : ℕ) : x ≤ sub_fin_succ j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [tower_step_recurrence]; exact ih.trans Nat.lt_two_pow_self.le

theorem tower_index_additive (i j x : ℕ) : sub_fin_succ (i + j) x = sub_fin_succ i (sub_fin_succ j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, tower_step_recurrence, tower_step_recurrence, ih]

theorem tower_monotone_both_args_entropy_density_shifted_bounds {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : sub_fin_succ i x ≤ sub_fin_succ j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, tower_index_additive]
  exact (f_h_monotone i hxy).trans (iterate_increasing k _)

theorem tower_double_bound : ∀ j, 1 ≤ j → ∀ x, 2 * sub_fin_succ j x ≤ sub_fin_succ j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [tower_step_recurrence, tower_step_recurrence]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ sub_fin_succ (j + 1) x ≤ 2 ^ sub_fin_succ (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := tower_double_bound (j + 1) (by omega) x
    have h2 : 1 ≤ sub_fin_succ (j + 1) x := by
      have := @Nat.one_le_two_pow (sub_fin_succ j x)
      rwa [← tower_step_recurrence] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem tower_square_bound_entropy_density_shifted_bounds (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : sub_fin_succ j x ^ 2 ≤ sub_fin_succ j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [tower_step_recurrence, tower_step_recurrence, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := tower_double_bound i (by omega) x; omega)

theorem iterated_exp_supermultiplicative (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ sub_fin_succ j x) (hz : z ≤ sub_fin_succ j x) :
    y * z ≤ sub_fin_succ j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (tower_square_bound_entropy_density_shifted_bounds j hj x))

private theorem tower_large_bound_lemma (d n u g : ℕ) (hu : u = sub_fin_succ 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (sub_fin_succ 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      sub_fin_succ 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = sub_fin_succ 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have h_pow_ten : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (f_h_monotone 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [h_pow_ten]; omega))
  have pow_k_eq_16 : sub_fin_succ 3 1 = 16 := rfl
  have h_u_ge_sixteen : 16 ≤ u := by rw [hu, ← pow_k_eq_16]; exact f_h_monotone 3 (by omega)
  have h_sq_le_succ : ∀ y x, y ≤ sub_fin_succ 3 x → y ^ 2 ≤ sub_fin_succ 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (tower_square_bound_entropy_density_shifted_bounds 3 (by norm_num) x)
  have hu2 : u + 2 ≤ sub_fin_succ 3 (a + 1) := by
    have := tower_double_bound 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ sub_fin_succ 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ sub_fin_succ 3 (a + 3) := h_sq_le_succ _ _ (h_sq_le_succ _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ sub_fin_succ 3 (a + 3) := h4
  have h_succ_bound : g + 1 ≤ sub_fin_succ 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left h_u_ge_sixteen 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ sub_fin_succ 3 (a + 3) := h_sq_le_succ _ _ (h_sq_le_succ _ _ (h_sq_le_succ _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ sub_fin_succ 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h_u_ge_sixteen 5
      have ten_pow_eight : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have pow_16_5 : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [ten_pow_eight, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (h_sq_le_succ _ _ (h_sq_le_succ _ _ h_succ_bound))
  have eight_le_e : E ≤ sub_fin_succ 8 (a + 5) := by
    have := tower_index_additive 5 3 (a + 5)
    rw [hE]; exact (f_h_monotone 5 hV).trans this.ge
  have implies_euclidean_plane : E + 2 ≤ sub_fin_succ 8 (a + 6) := by
    have h1 : 2 * sub_fin_succ 8 (a + 5) ≤ sub_fin_succ 8 (a + 6) := tower_double_bound 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ sub_fin_succ 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (iterate_increasing 8 _)
    omega
  have iterate_bound_7 : g ≤ sub_fin_succ 7 (a + 6) := by
    have := tower_monotone_both_args_entropy_density_shifted_bounds (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have h_eval_factorization : (E + 2) ^ g ≤ sub_fin_succ 8 (a + 7) :=
    calc (E + 2) ^ g ≤ sub_fin_succ 8 (a + 6) ^ g := Nat.pow_le_pow_left implies_euclidean_plane g
      _ = 2 ^ (sub_fin_succ 7 (a + 6) * g) := by rw [show sub_fin_succ 8 (a + 6) = 2 ^ sub_fin_succ 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ sub_fin_succ 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (iterated_exp_supermultiplicative 7 (by norm_num) le_rfl iterate_bound_7)
      _ = sub_fin_succ 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ sub_fin_succ 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) h_eval_factorization
  have eval_sum_result : 10 * 2 ^ (E + 2) ^ g ≤ sub_fin_succ 9 (a + 8) :=
    iterated_exp_supermultiplicative 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (iterate_increasing 9 _)) hR
  have house_pow_le_pow_house : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ sub_fin_succ 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ sub_fin_succ 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left eval_sum_result _
      _ = 2 ^ (sub_fin_succ 8 (a + 8) * (10 * (n + 1))) := by
          rw [show sub_fin_succ 9 (a + 8) = 2 ^ sub_fin_succ 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ sub_fin_succ 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (iterated_exp_supermultiplicative 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (iterate_increasing 8 _))))
      _ = sub_fin_succ 9 (a + 9) := rfl
  have first_map_eq : 2 ^ (u + 2) ^ 3 ≤ sub_fin_succ 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (tower_monotone_both_args_entropy_density_shifted_bounds (show 4 ≤ 9 by norm_num) (by omega))
  exact iterated_exp_supermultiplicative 9 (by norm_num) first_map_eq house_pow_le_pow_house

private theorem tower_power_bound_lemma (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * sub_fin_succ 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      sub_fin_succ 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have term_gvmkcf : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have h_mem_t_2 : h + 1 ≤ sub_fin_succ 8 c := term_gvmkcf.trans (iterate_increasing 8 c)
  rw [show sub_fin_succ 9 c = 2 ^ sub_fin_succ 8 c from rfl, show sub_fin_succ 9 (c + 1) = 2 ^ sub_fin_succ 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (tower_square_bound_entropy_density_shifted_bounds 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (sub_fin_succ 8 c) h_mem_t_2]

theorem entropy_method_main_result : entropy_method_data :=
  ⟨fun j _ _ h => f_h_monotone j h, iterate_increasing, tower_large_bound_lemma, tower_power_bound_lemma⟩

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
