module
public import Proofs.power_divisibility_squarefree

public section

noncomputable section

namespace valuation_height_bounds_4

open Finset Filter Topology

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

theorem main_theorem_17 : chain_to_squarefree_polynomial := by
  intro h_main_2 h_prop_3 h_applied_result n F k hk h_intro_var_12 η hη δ hδ
  obtain ⟨z₁, X₁, hX₁⟩ := h_intro_var_12 η hη (δ / 3) (by positivity)
  obtain ⟨z₂, hz₂⟩ := Metric.tendsto_atTop.1 (h_main_2 n F k) (δ / 3) (by positivity)
  set z := max z₁ z₂ with hz
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have q_pos_2 : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (6 * n * Q / δ))
  refine ⟨max (max X₁ X₂) 1, fun X hX a b h_liminf_bound => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have h_pos_x : 0 < X := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hX)
  have hL : 0 < X ^ η := Real.rpow_pos_of_pos h_pos_x η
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
  have mid_bound := h_applied_result n good_function_structure_probabilistic_independence_bounds Q q_pos_2 h_total_coeff_2 a b (X ^ η) hL fun i => (h_liminf_bound i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_intro_37.ne'] at mid_bound
  have hT : (count_large_square_divisor F z a b : ℝ) ≤ δ / 3 * #(Icc a b) := by
    refine le_trans ?_ (hX₁ X hX1 a b h_liminf_bound)
    unfold count_large_square_divisor
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    obtain ⟨hxB, p, hp, h_z_pow_eq, hd⟩ := hx
    exact ⟨hxB, p, hp, lt_of_le_of_lt (le_max_left _ _) h_z_pow_eq, hd⟩
  have g_norm_bound : (count_k_power_free_values F k a b : ℝ) ≤ #{x ∈ Icc a b | good_function_structure_probabilistic_independence_bounds x} := by
    unfold count_k_power_free_values
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst h_bounded_3
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have h_ga_le_as : (#{x ∈ Icc a b | good_function_structure_probabilistic_independence_bounds x} : ℝ) ≤
      (count_k_power_free_values F k a b : ℝ) + count_large_square_divisor F z a b := by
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
  have hN : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  have he : 2 * n * Q / X ^ η ≤ δ / 3 := by
    have reduction_coordinate_height_dichotomy := (div_le_iff₀ hδ).1 (hX₂ X hX2)
    rw [div_le_iff₀ hL]
    nlinarith
  have coroot_commutes_with_other_e := mul_le_mul_of_nonneg_right he hN
  have hPc := abs_lt.1 (by simpa [Real.dist_eq] using hz₂ z (le_max_right _ _))
  have hP1 := mul_le_mul_of_nonneg_right hPc.1.le hN
  have hP2 := mul_le_mul_of_nonneg_right hPc.2.le hN
  have hB := abs_le.1 mid_bound
  rw [abs_le]
  constructor <;> nlinarith
