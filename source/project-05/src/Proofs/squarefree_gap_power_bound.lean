module
public import Proofs.squarefree_gap_count
public import Proofs.squarefree_gap_density

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace q_bound_by_x_squared_2

theorem q_bound_by_x_squared (J q M R C : ℕ) (x : ℝ) (hx : 0 < x) (q_ne_zero_x : q * R ≤ M)
    (hR : x ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * R) (hM : (M : ℝ) ≤ (4 * x) ^ J)
    (hC : (4 : ℝ) ^ J * C ≤ Real.sqrt x) : (q : ℝ) ≤ x ^ 2 := by
  have hy : 0 < x ^ ((J : ℝ) - 1 - 1 / 2) := Real.rpow_pos_of_pos hx _
  have e1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one]
  have hxJ : x ^ J = x ^ ((J : ℝ) - 1 - 1 / 2) * (x * Real.sqrt x) := by
    rw [e1, ← Real.rpow_add hx, ← Real.rpow_natCast]
    congr 1
    ring
  have q_mul_r_le_m : (q : ℝ) * R ≤ M := by exact_mod_cast q_ne_zero_x
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h1 : (q : ℝ) * x ^ ((J : ℝ) - 1 - 1 / 2) ≤
      4 ^ J * C * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) :=
    calc (q : ℝ) * x ^ ((J : ℝ) - 1 - 1 / 2) ≤ q * (C * R) :=
          mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ = C * (q * R) := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_left q_mul_r_le_m valuation_compat_3
      _ ≤ C * (4 * x) ^ J := mul_le_mul_of_nonneg_left hM valuation_compat_3
      _ = 4 ^ J * C * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) := by
          rw [mul_pow, hxJ]; ring
  have h2 : (q : ℝ) ≤ 4 ^ J * C * (x * Real.sqrt x) := le_of_mul_le_mul_right h1 hy
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc (q : ℝ) ≤ 4 ^ J * C * (x * Real.sqrt x) := h2
    _ ≤ Real.sqrt x * (x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg hx.le (Real.sqrt_nonneg x))
    _ = x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = x ^ 2 := by rw [hs]; ring

end q_bound_by_x_squared_2

open squarefree_run_bounds q_bound_by_x_squared_2 in
theorem restatement_of_equal_sums_powers_main : q_bound_by_x_squared_2 := by
  intro c h_intro_var_3 h_extra_60 h_bilinear_bound_2 h_approximation_3 h_2 k hk x t m hx ht hxm exponential_inverse_for_level_two h_defect_zero
  set J := 60 * k with def_j_eq
  set C := c J 1
  have hJ1 : 1 ≤ J := by omega
  have tower_height_le_j : (J : ℝ) = 60 * k := by rw [def_j_eq]; push_cast; ring
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_power_bound_3 : (4 ^ J * C) ^ 2 ≤ x := le_trans (Nat.le_succ _) hx
  have hx1 : 1 ≤ x := le_trans (Nat.le_add_left 1 _) hx
  have lam_ge_hundred : 100 ≤ t := le_trans (Nat.le_add_left 100 (J ^ 2)) ht
  have htm : t < m := non_squarefree_run_length_bound m t (by omega) h_defect_zero
  classical
  set S : Finset ℕ := (Finset.Icc 1 t).filter
    (fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i) with hS
  have h_encard_le_card : (t : ℝ) ≤ 7 * S.card := by
    have h := h_extra_60 m t (by omega) h_defect_zero
    have h_set_eq_singleton : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i} = ↑S := by
      ext i
      simp [hS, and_assoc]
    rwa [h_set_eq_singleton, Set.ncard_coe_finset] at h
  have s_in_sublattice : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have s_le_ex_s : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose! P hPp h_bound_41 h_divides_2 using s_le_ex_s
  have h_injective : Set.InjOn P ↑S := by
    intro i hi i' hi' he
    have norm_inv_two_i_complex_le_one := s_in_sublattice i hi
    have term_upwruy := s_in_sublattice i' hi'
    exact square_divisor_uniqueness lam_ge_hundred (h_bound_41 i hi) norm_inv_two_i_complex_le_one.1 norm_inv_two_i_complex_le_one.2 term_upwruy.1 term_upwruy.2 (h_divides_2 i hi) (he ▸ h_divides_2 i' hi')
  obtain ⟨b, h_left_kernel_9, h_result_14⟩ := h_approximation_3 J t S hJ1 (le_trans (Nat.le_add_right _ _) ht) s_in_sublattice h_encard_le_card
  set B := S.filter (fun i => b < i ∧ i ≤ b + J)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have card_b_le_g : 4 * k ≤ B.card := by
    have h : ((4 * k : ℕ) : ℝ) ≤ B.card := by
      rw [tower_height_le_j] at h_result_14
      push_cast
      linarith
    exact_mod_cast h
  set s := B.image P with hs
  have h_mul_vec_injective : Set.InjOn P ↑B := Set.InjOn.mono (Finset.coe_subset.mpr hBS) h_injective
  have hscard : s.card = B.card := Finset.card_image_of_injOn h_mul_vec_injective
  have h_all_prime : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hPp i (hBS hi)
  set M := ∏ j ∈ Finset.Ioc (m + b) (m + b + J), j
  have m_pos_x : 0 < M := Finset.prod_pos fun j hj => by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have prod_squarefree : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' kernel_nonzero => ?_)
      (fun p hp => (h_all_prime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h_all_prime p hp) (h_all_prime p' hp')).mpr kernel_nonzero)
  have hqdvd : (∏ p ∈ s, p) ^ 2 ∣ M := by
    rw [← Finset.prod_pow, hs, Finset.prod_image h_mul_vec_injective]
    calc ∏ i ∈ B, P i ^ 2 ∣ ∏ i ∈ B, (m + i) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => h_divides_2 i (hBS hi))
      _ = ∏ j ∈ B.image (fun i => m + i), j :=
          by rw [Finset.prod_image (fun i _ i' _ h => Nat.add_left_cancel h)]
      _ ∣ M := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ (fun j hj => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ioc]
          omega
  have delta_bound_hypothesis : ((m + b : ℕ) : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * radical_diophantine_approximation_height_bounds M := by
    have h := h_intro_var_3 J hJ1 1 (m + b) (by omega)
    rwa [Nat.cast_one, one_add_one_eq_two] at h
  have q_ne_zero_x := h_bilinear_bound_2 M _ m_pos_x prod_squarefree hqdvd
  have place_log_norm_bound : (M : ℝ) ≤ (4 * x) ^ J := by
    have h : M ≤ (4 * x) ^ J :=
      calc M ≤ (m + b + J) ^ J := by
            have h := Finset.prod_le_pow_card (Finset.Ioc (m + b) (m + b + J)) (fun j => j) (m + b + J)
              (fun j hj => (Finset.mem_Ioc.mp hj).2)
            simpa using h
        _ ≤ (4 * x) ^ J := Nat.pow_le_pow_left (by omega) J
    exact_mod_cast h
  have exp_nilpotent_intertiner : (0 : ℝ) ≤ (J : ℝ) - 1 - 1 / 2 := by rw [tower_height_le_j]; linarith
  have h_alpha_coord_eq : (x : ℝ) ≤ ((m + b : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ m + b)
  have height_bound_8 : (x : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * radical_diophantine_approximation_height_bounds M :=
    le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h_alpha_coord_eq exp_nilpotent_intertiner) delta_bound_hypothesis
  have hc_quotient : (4 : ℝ) ^ J * C ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast h_power_bound_3
  have hq : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 :=
    q_bound_by_x_squared J _ M (radical_diophantine_approximation_height_bounds M) C x (by positivity) q_ne_zero_x height_bound_8 place_log_norm_bound hc_quotient
  have hq' : ∏ p ∈ s, p ≤ x ^ 2 := by exact_mod_cast hq
  obtain ⟨u, hus, hucard, eta_in_interval⟩ :=
    h_2 s k (hscard ▸ card_b_le_g) (fun p hp => (h_all_prime p hp).one_lt.le)
  have hu2 : (∏ p ∈ u, p) ^ 2 ≤ x := by
    have h : ((∏ p ∈ u, p) ^ 2) ^ 2 ≤ x ^ 2 := by
      rw [← pow_mul]
      exact le_trans eta_in_interval hq'
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
  set e := u.orderEmbOfFin hucard
  have hex : ∀ j : Fin k, ∃ i ∈ B, P i = e j :=
    fun j => Finset.mem_image.mp (hus (u.orderEmbOfFin_mem hucard j))
  choose I hIB hIP using hex
  refine ⟨m + b + 1, fun j => I j - b - 1, ⇑e, by omega, by omega, ?_, ?_, e.injective,
    ?_, ?_, ?_⟩
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    show I j - b - 1 < J
    omega
  · intro j
    rw [← hIP j]
    exact hPp _ (hBS (hIB j))
  · intro j
    rw [← hIP j]
    exact h_bound_41 _ (hBS (hIB j))
  · calc ∏ j, e j ^ 2 = ∏ p ∈ u, p ^ 2 := by
          conv_rhs => rw [← u.image_orderEmbOfFin_univ hucard]
          rw [Finset.prod_image (fun a _ a' _ h => e.injective h)]
      _ = (∏ p ∈ u, p) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ x := hu2
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    have h : m + b + 1 + (I j - b - 1) = m + I j := by omega
    dsimp only
    rw [h, ← hIP j]
    exact h_divides_2 _ (hBS (hIB j))

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
