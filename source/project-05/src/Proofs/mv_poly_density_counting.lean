module
public import Proofs.squarefree_bezout_resultant
public import Proofs.periodic_predicate_counting
public import Proofs.local_density_root_counting

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Finset

variable {n : ℕ}

private lemma fin_interval_cardinality (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma mv_poly_count_divisible_by_q_bound (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    count_divisible_by_q F q ≤ q ^ n := by
  unfold count_divisible_by_q
  rw [← fin_interval_cardinality q]
  exact card_filter_le _ _

private lemma mv_poly_density_nondivisible_by_p_nonneg (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ density_nondivisible_by_p_k F k p := by
  unfold density_nondivisible_by_p_k
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (count_divisible_by_q F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := mv_poly_count_divisible_by_q_bound F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma mv_poly_product_density_nonneg (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ product_density_up_to_z F k z :=
  prod_nonneg fun _ hp => mv_poly_density_nondivisible_by_p_nonneg F k (mem_filter.1 hp).2

private lemma eval_congruence_mod_q (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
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

private lemma eval_shift_by_single_q (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply eval_congruence_mod_q
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def prime_power_product_local_density_root_counting (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma prime_power_product_pos (k w : ℕ) : 0 < prime_power_product_local_density_root_counting k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def not_divisible_by_prime_power (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma density_approximation_bound_local_density_root_counting_3 (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (depth_bound_hypothesis : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | not_divisible_by_prime_power F k w x} : ℝ) -
        product_density_up_to_z F k w * #(Icc a b)| ≤
      2 * n * prime_power_product_local_density_root_counting k w / L * #(Icc a b) := by
  have q_pos_2 := prime_power_product_pos k w
  have h_total_coeff_2 : ∀ (x : Fin n → ℤ) (i : Fin n),
      not_divisible_by_prime_power F k w (x + Pi.single i (prime_power_product_local_density_root_counting k w : ℤ)) ↔
        not_divisible_by_prime_power F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (eval_shift_by_single_q F (prime_power_product_local_density_root_counting k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (prime_power_product_local_density_root_counting k w : ℤ) - 1) |
      not_divisible_by_prime_power F k w x} : ℝ) =
      (prime_power_product_local_density_root_counting k w : ℝ) ^ n * product_density_up_to_z F k w := by
    unfold not_divisible_by_prime_power prime_power_product_local_density_root_counting
    convert polynomial_density_exact_formula_local_density_root_counting_2 n F k w
  have h_intro_37 : (0 : ℝ) < (prime_power_product_local_density_root_counting k w : ℝ) ^ n := pow_pos (by exact_mod_cast q_pos_2) n
  have mid_bound := periodic_set_counting_bound_main n _ _ q_pos_2 h_total_coeff_2 a b L hL depth_bound_hypothesis
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_intro_37.ne', mul_comm (#(Icc a b) : ℝ)] at mid_bound
  exact mid_bound

open scoped Classical in
private lemma density_comparison_with_error (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | not_divisible_by_prime_power F k z x} ≤
      #{x ∈ Icc a b | not_divisible_by_prime_power F k w x} + count_large_square_divisor F z a b := by
  unfold count_large_square_divisor
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : not_divisible_by_prime_power F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold not_divisible_by_prime_power at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨h_submodule_pow_le, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma box_density_lower_bound {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    box_symmetric_with_width (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have complexification_tensor_lift : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le complexification_tensor_lift hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma density_difference_bound (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, box_symmetric_with_width X η lo hi →
      (count_large_square_divisor F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    product_density_up_to_z F k z - product_density_up_to_z F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := product_density_up_to_z F k z - product_density_up_to_z F k w - δ with h_epsilon_def
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * prime_power_product_local_density_root_counting k z + 2 * n * prime_power_product_local_density_root_counting k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have complexification_tensor_lift : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have log_l_bound : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have h_extend_scalars_2 : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have h_pow_pos_5 : (0 : ℝ) < L := by linarith
  have struct_factor_bound_def : 1 ≤ L := by exact_mod_cast complexification_tensor_lift.le
  have depth_bound_hypothesis : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have h_det_eq := abs_le.1 (density_approximation_bound_local_density_root_counting_3 F k z 0 (fun _ => (L : ℤ)) L h_pow_pos_5 depth_bound_hypothesis)
  have h_submodule_le := abs_le.1 (density_approximation_bound_local_density_root_counting_3 F k w 0 (fun _ => (L : ℤ)) L h_pow_pos_5 depth_bound_hypothesis)
  have h_tl_upper_bound := hT L log_l_bound 0 (fun _ => (L : ℤ)) (box_density_lower_bound struct_factor_bound_def hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | not_divisible_by_prime_power F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | not_divisible_by_prime_power F k w x} +
        count_large_square_divisor F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast density_comparison_with_error F hk 0 (fun _ => (L : ℤ))
  have h_pos_n : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have v_le_bound_expr : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * prime_power_product_local_density_root_counting k z / L * N + 2 * n * prime_power_product_local_density_root_counting k w / L * N := by
      rw [hM]
      ring
    rw [e, h_epsilon_def]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right v_le_bound_expr h_pos_n
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 h_extend_scalars_2
  have h3 : M / L < ε := (div_lt_iff₀ h_pow_pos_5).2 (by linarith)
  linarith

theorem main_density_approximation_theorem : density_approximation_bound_local_density_root_counting_2 := by
  intro n F k z δ η X₁ hk _ eta_le_one_2 hT
  have hbdd : BddBelow (Set.range fun w => product_density_up_to_z F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact mv_poly_product_density_nonneg F k w⟩
  have ideal_restriction_norm_bound : product_density_up_to_z F k z - δ ≤ infimum_density F k := by
    unfold infimum_density
    refine le_ciInf fun w => ?_
    have h := density_difference_bound F (w := w) hk eta_le_one_2 hT
    linarith
  have bound_monotone_exponent : infimum_density F k ≤ product_density_up_to_z F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end valuation_height_bounds_4.residue_field_derivations
