module

public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Finset

private lemma eval_congruence_mod_q {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma eval_shift_by_single_q {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply eval_congruence_mod_q
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma prod_primes_pow_le_four_pow (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm k z, pow_mul]
  have h := primorial_le_four_pow z
  unfold primorial at h
  exact Nat.pow_le_pow_left h k

private lemma root_bound_from_power_local_density_root_counting {M X : ℝ} (a : ℕ) (hM : 0 ≤ M) (hX : M ^ (a + 1) ≤ X) :
    M ≤ X ^ (1 / ((a : ℝ) + 1)) := by
  have h1 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    Real.rpow_le_rpow (pow_nonneg hM _) hX (by positivity)
  have h2 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) = M := by
    rw [one_div, show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero a)
  rwa [h2] at h1

theorem final_multivariate_consequence_local_density_root_counting_2 : final_multivariate_consequence_local_density_root_counting_3 := by
  intro h_prop_3 h_applied_result h_aeval_nonzero h_intro_var_12 C hC n F hF e H hFH k hk a b X hX lo hi h_liminf_bound
  set z := recursive_bound_with_b n e H a (3 * b + 2) with hz
  have h_eta_pos : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have eta_le_one_2 : 1 / ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have q_pos_2 : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  have q_ge_four : Q ≤ 4 ^ (k * z) := prod_primes_pow_le_four_pow k z
  set M : ℕ := 6 * n * (b + 1) * 4 ^ (k * z) + 1 with hM
  have recursive_bound_le_x : ((recursive_bound_with_C C n e H a (3 * b + 2) : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ hX
    exact_mod_cast Nat.le_add_right _ _
  have block_action_eq : (M : ℝ) ^ (a + 1) ≤ X := by
    refine le_trans ?_ hX
    have h : M ^ (a + 1) ≤ recursive_bound_with_C C n e H a (3 * b + 2) + M ^ (a + 1) :=
      Nat.le_add_left _ _
    exact_mod_cast h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left 1 _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hM1) block_action_eq
  have h_pos_x : 0 < X := by linarith
  have hL : (M : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    root_bound_from_power_local_density_root_counting a (by positivity) block_action_eq
  have h_pow_pos_5 : 0 < X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_pos_of_pos h_pos_x _
  obtain ⟨good_function_structure_probabilistic_independence_bounds, h_bounded_3⟩ : ∃ good_function_structure_probabilistic_independence_bounds : (Fin n → ℤ) → Prop, good_function_structure_probabilistic_independence_bounds = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have h_total_coeff_2 : ∀ (x : Fin n → ℤ) (i : Fin n),
      good_function_structure_probabilistic_independence_bounds (x + Pi.single i (Q : ℤ)) ↔ good_function_structure_probabilistic_independence_bounds x := by
    intro x i
    subst h_bounded_3
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (eval_shift_by_single_q F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | good_function_structure_probabilistic_independence_bounds x} : ℝ) =
      (Q : ℝ) ^ n * product_density_up_to_z F k z := by
    subst h_bounded_3
    convert h_prop_3 n F k z
  have h_intro_37 : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast q_pos_2) n
  have mid_bound := h_applied_result n good_function_structure_probabilistic_independence_bounds Q q_pos_2 h_total_coeff_2 lo hi (X ^ (1 / ((a : ℝ) + 1))) h_pow_pos_5
    fun i => (h_liminf_bound i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_intro_37.ne'] at mid_bound
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h3 : ((3 * b + 2 : ℕ) : ℝ) + 1 = 3 * ((b : ℝ) + 1) := by push_cast; ring
  have h_recursive_bound : ∀ X' ≥ ((recursive_bound_with_C C n e H a (3 * b + 2) : ℕ) : ℝ), ∀ lo' hi' : Fin n → ℤ,
      box_symmetric_with_width X' (1 / ((a : ℝ) + 1)) lo' hi' →
        (count_large_square_divisor F z lo' hi' : ℝ) ≤ 1 / (3 * ((b : ℝ) + 1)) * #(Icc lo' hi') := by
    intro X' hX' lo' hi' h_box_sym
    refine (h_intro_var_12 C hC n F hF e H hFH a (3 * b + 2) X' hX' lo' hi' h_box_sym).trans (le_of_eq ?_)
    rw [h3]
    ring
  have hT := h_recursive_bound X recursive_bound_le_x.ge lo hi h_liminf_bound
  have hD := h_aeval_nonzero n F k z (1 / (3 * ((b : ℝ) + 1))) (1 / ((a : ℝ) + 1))
    ((recursive_bound_with_C C n e H a (3 * b + 2) : ℕ) : ℝ) hk h_eta_pos eta_le_one_2 h_recursive_bound
  have g_norm_bound : (count_k_power_free_values F k lo hi : ℝ) ≤ #{x ∈ Icc lo hi | good_function_structure_probabilistic_independence_bounds x} := by
    unfold count_k_power_free_values
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst h_bounded_3
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have h_ga_le_as : (#{x ∈ Icc lo hi | good_function_structure_probabilistic_independence_bounds x} : ℝ) ≤
      (count_k_power_free_values F k lo hi : ℝ) + count_large_square_divisor F z lo hi := by
    unfold count_k_power_free_values count_large_square_divisor
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, h_g_def_2⟩ := hx
    by_cases hpf : k_th_power_free k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra kernel_nonzero
          push Not at kernel_nonzero
          exact hpf ⟨h0, kernel_nonzero⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst h_bounded_3
        exact h_g_def_2 p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have he : 2 * n * Q / X ^ (1 / ((a : ℝ) + 1)) ≤ 1 / (3 * ((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ h_pow_pos_5 (by positivity)]
    have exp_simplify : (Q : ℝ) ≤ 4 ^ (k * z) := by exact_mod_cast q_ge_four
    have hMr : (M : ℝ) = 6 * n * ((b : ℝ) + 1) * 4 ^ (k * z) + 1 := by
      rw [hM]
      push_cast
      ring
    have H_product_rule : (n : ℝ) * ((b : ℝ) + 1) * Q ≤ n * ((b : ℝ) + 1) * 4 ^ (k * z) :=
      mul_le_mul_of_nonneg_left exp_simplify (by positivity)
    nlinarith
  have hN : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have coroot_commutes_with_other_e := mul_le_mul_of_nonneg_right he hN
  have hD1 := mul_le_mul_of_nonneg_right hD.1 hN
  have local_cont_diff_congruence_2 := mul_le_mul_of_nonneg_right hD.2 hN
  have hB := abs_le.1 mid_bound
  have hw : (#(Icc lo hi) : ℝ) / ((b : ℝ) + 1) =
      3 * (1 / (3 * ((b : ℝ) + 1)) * #(Icc lo hi)) := by
    field_simp
  rw [abs_le, hw]
  constructor <;> nlinarith

end valuation_height_bounds_4.residue_field_derivations
